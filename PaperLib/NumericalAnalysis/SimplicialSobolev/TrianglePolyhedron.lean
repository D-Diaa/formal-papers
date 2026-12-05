module

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import PaperLib.NumericalAnalysis.SimplicialSobolev.ReferenceSobolev
public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Triangle Polyhedral Geometry, 1D Facet Integrals, and Shape Regularity

Develops the Euclidean, affine, and polyhedral geometry of nondegenerate planar triangles
$T = (v_0, v_1, v_2)$ in `Vec2 = EuclideanSpace ℝ (Fin 2)` together with the 1D Hausdorff segment
integration formula and scale-invariant shape-regularity bounds:

1. **Planar triangle geometry**: signed area `triangleSignedAreaPts`/`triangleSignedArea`,
   equivalence with affine independence, unsigned area `triangleArea`, quarter-turn `rot90Vec2`,
   open triangle `openTriangle`, edges `triangleEdge`, lengths `triangleEdgeLength`, outward unit
   normals `triangleNormal`, offsets `triangleOffset`, `refTriangle`, affine chart `triangleChart`,
   diameter `triangleDiam`, incenter `triangleIncenter`, inradius `triangleInradius`, and
   `IsShapeRegularTriangle`.
2. **Polyhedral identifications & 1D Hausdorff integrals**: identification of `openTriangle T` with
   `TauCeti.openPolyhedron`, `T.closedInterior` with `TauCeti.closedPolyhedron`, and facets with
   `triangleEdge T`; unit normals, distinctness, ridge `μHE[1]`-nullity, chart image laws, area
   `volume (openTriangle T) = volume T.closedInterior = ENNReal.ofReal (triangleArea T)`, and 1D
   Hausdorff segment integration on `[a, b] ⊂ ℝ²`.
3. **Shape-regularity bounds**: `2 * triangleInradius T ≤ triangleDiam T`, edge/area/operator-norm
   comparability under `IsShapeRegularTriangle σ T`, `5`-shape-regularity of `uniformTriMesh N hN`
   and `refTriangle`, and a negative separation witness `exists_not_isShapeRegularTriangle`.

## Main declarations

* Geometry & regularity: `triangleSignedAreaPts`,
  `affineIndependent_iff_triangleSignedAreaPts_ne_zero`, `triangleSignedArea`, `triangleArea`,
  `triangleArea_pos`, `rot90Vec2`, `openTriangle`, `triangleEdge`, `triangleEdgeLength`,
  `triangleEdgeLength_pos`, `triangleEdge_injective`, `triangleNormal`, `triangleOffset`,
  `refTriangle`, `triangleChart`, `triangleDiam`, `triangleIncenter`, `triangleInradius`,
  `IsShapeRegularTriangle`.
* Polyhedral & 1D Hausdorff: `openTriangle_eq_openPolyhedron`, `closedInterior_eq_closedPolyhedron`,
  `polyhedronFacet_triangle_eq_triangleEdge`, `norm_triangleNormal`, `pairwise_ne_triangleNormal`,
  `euclideanHausdorffMeasure_triangleEdge_inter_eq_zero`, `triangleChart_image_refOpenPolyhedron`,
  `triangleChart_image_refClosedPolyhedron`, `volume_openTriangle`,
  `volume_closedInterior_triangle`, `setIntegral_segment_euclideanHausdorffMeasure_one`,
  `euclideanHausdorffMeasure_one_segment`.
* Bounds & witnesses: `two_mul_triangleInradius_le_triangleDiam`,
  `IsShapeRegularTriangle.two_div_mul_triangleDiam_le_edgeLength`,
  `IsShapeRegularTriangle.triangleDiam_sq_div_le_triangleArea`,
  `triangleArea_le_sqrt_three_div_four_mul_triangleDiam_sq`, `opNorm_triangleChart_linear_le`,
  `opNorm_triangleChart_symm_linear_le`,
  `IsShapeRegularTriangle.opNorm_triangleChart_symm_linear_le`,
  `isShapeRegularTriangle_uniformTriMesh`, `isShapeRegularTriangle_refTriangle`,
  `exists_not_isShapeRegularTriangle`.
-/

@[expose] public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Planar Triangle Geometry, Charts, Normals, and Shape Regularity -/

section PlanarTriangleGeometry

/-- Signed area `1/2 * det(v 1 - v 0, v 2 - v 0)` of a vertex triple `v : Fin 3 → Vec2`. -/
def triangleSignedAreaPts (v : Fin 3 → Vec2) : ℝ :=
  (((v 1 0 - v 0 0) * (v 2 1 - v 0 1)) - ((v 2 0 - v 0 0) * (v 1 1 - v 0 1))) / 2

theorem triangleSignedAreaPts_def (v : Fin 3 → Vec2) :
    triangleSignedAreaPts v =
      (((v 1 0 - v 0 0) * (v 2 1 - v 0 1)) - ((v 2 0 - v 0 0) * (v 1 1 - v 0 1))) / 2 := rfl

/-- Three points in `Vec2` are affinely independent iff their signed area is nonzero. -/
theorem affineIndependent_iff_triangleSignedAreaPts_ne_zero (v : Fin 3 → Vec2) :
    AffineIndependent ℝ v ↔ triangleSignedAreaPts v ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3)), Fintype.linearIndependent_iff]
  let u₁ : Vec2 := v 1 -ᵥ v 0
  let u₂ : Vec2 := v 2 -ᵥ v 0
  have heval : ∀ (g : Fin 2 → ℝ),
      (∑ i : Fin 2, g i • (((fun j : {x : Fin 3 // x ≠ 0} ↦ v j -ᵥ v 0) ∘
          finSuccAboveEquiv (0 : Fin 3)) i)) =
        g 0 • u₁ + g 1 • u₂ := fun g ↦ by
    rw [Fin.sum_univ_two]; rfl
  let det2 : ℝ := u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1
  have hdet_eq : triangleSignedAreaPts v = det2 / 2 := by
    rw [triangleSignedAreaPts_def]; simp [u₁, u₂, det2, vsub_eq_sub]
  constructor
  · intro hlin hzero
    have hdet0 : det2 = 0 := by linarith [hdet_eq ▸ hzero]
    by_cases hu₁ : u₁ = 0
    · have h0 := hlin ![1, 0] (by rw [heval, hu₁]; simp) 0; norm_num at h0
    · by_cases hu₂0 : u₂ 0 = 0 ∧ u₂ 1 = 0
      · have hu₂ : u₂ = 0 := by ext i; fin_cases i <;> simp [hu₂0.1, hu₂0.2]
        have h1 := hlin ![0, 1] (by rw [heval, hu₂]; simp) 1; norm_num at h1
      · have hc : ∃ c : ℝ, u₂ = c • u₁ := by
          by_cases h10 : u₁ 0 = 0
          · have h11 : u₁ 1 ≠ 0 := fun h11 ↦ hu₁ (by ext i; fin_cases i <;> simp [h10, h11])
            have h20 : u₂ 0 = 0 := by
              have hdet0' : u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 = 0 := hdet0
              rw [h10, zero_mul, zero_sub, neg_eq_zero] at hdet0'
              exact (mul_eq_zero.mp hdet0').resolve_right h11
            refine ⟨u₂ 1 / u₁ 1, by ext i; fin_cases i <;> simp [h10, h20, div_mul_cancel₀ _ h11]⟩
          · refine ⟨u₂ 0 / u₁ 0, ?_⟩
            ext i; fin_cases i
            · exact (div_mul_cancel₀ _ h10).symm
            · have : u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 = 0 := hdet0
              change u₂ 1 = (u₂ 0 / u₁ 0) * u₁ 1
              rw [div_mul_eq_mul_div, eq_div_iff h10, mul_comm]; linarith
        obtain ⟨c, hc⟩ := hc
        have h1 := hlin ![c, -1] (by rw [heval]; ext i; fin_cases i <;> simp [hc]) 1
        norm_num at h1
  · intro hne g hg i
    have hdet_ne : det2 ≠ 0 := fun h ↦ hne (by rw [hdet_eq, h, zero_div])
    rw [heval] at hg
    have hx0 := congrArg (fun x : Vec2 ↦ x 0) hg
    have hx1 := congrArg (fun x : Vec2 ↦ x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hx0 hx1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
      calc det2 * g 0 = u₂ 1 * (g 0 * u₁ 0 + g 1 * u₂ 0) - u₂ 0 * (g 0 * u₁ 1 + g 1 * u₂ 1) := by
            simp [det2]; ring
        _ = 0 := by rw [hx0, hx1]; ring)).resolve_left hdet_ne
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
      calc det2 * g 1 = u₁ 0 * (g 0 * u₁ 1 + g 1 * u₂ 1) - u₁ 1 * (g 0 * u₁ 0 + g 1 * u₂ 0) := by
            simp [det2]; ring
        _ = 0 := by rw [hx0, hx1]; ring)).resolve_left hdet_ne
    fin_cases i <;> assumption

/-- Signed area `mathcal{A}(T)` of a nondegenerate planar triangle `T : Affine.Triangle ℝ Vec2`. -/
def triangleSignedArea (T : Affine.Triangle ℝ Vec2) : ℝ := triangleSignedAreaPts T.points

theorem triangleSignedArea_def (T : Affine.Triangle ℝ Vec2) :
    triangleSignedArea T = triangleSignedAreaPts T.points := rfl

theorem triangleSignedArea_ne_zero (T : Affine.Triangle ℝ Vec2) : triangleSignedArea T ≠ 0 :=
  (affineIndependent_iff_triangleSignedAreaPts_ne_zero T.points).mp T.independent

/-- Area `|T| = |mathcal{A}(T)|` of a planar triangle `T : Affine.Triangle ℝ Vec2`. -/
def triangleArea (T : Affine.Triangle ℝ Vec2) : ℝ := |triangleSignedArea T|

theorem triangleArea_def (T : Affine.Triangle ℝ Vec2) :
    triangleArea T = |triangleSignedArea T| := rfl

theorem triangleArea_pos (T : Affine.Triangle ℝ Vec2) : 0 < triangleArea T :=
  abs_pos.mpr (triangleSignedArea_ne_zero T)

theorem triangleArea_nonneg (T : Affine.Triangle ℝ Vec2) : 0 ≤ triangleArea T :=
  (triangleArea_pos T).le

/-- Counterclockwise quarter-turn rotation `R_{π/2}(x₁, x₂) = (-x₂, x₁)` on `Vec2`. -/
def rot90Vec2 (x : Vec2) : Vec2 := vec2 (-(x 1)) (x 0)

theorem rot90Vec2_def (x : Vec2) : rot90Vec2 x = vec2 (-(x 1)) (x 0) := rfl

@[simp, grind =] theorem rot90Vec2_zero_coord (x : Vec2) : rot90Vec2 x 0 = -(x 1) := rfl

@[simp, grind =] theorem rot90Vec2_one_coord (x : Vec2) : rot90Vec2 x 1 = x 0 := rfl

@[simp] theorem rot90Vec2_vec2 (a b : ℝ) : rot90Vec2 (vec2 a b) = vec2 (-b) a := rfl

@[simp] theorem rot90Vec2_add (x y : Vec2) : rot90Vec2 (x + y) = rot90Vec2 x + rot90Vec2 y := by
  ext i; fin_cases i <;> simp [rot90Vec2_def]; ring

@[simp] theorem rot90Vec2_sub (x y : Vec2) : rot90Vec2 (x - y) = rot90Vec2 x - rot90Vec2 y := by
  ext i; fin_cases i <;> simp [rot90Vec2_def]; ring

@[simp] theorem rot90Vec2_smul (c : ℝ) (x : Vec2) : rot90Vec2 (c • x) = c • rot90Vec2 x := by
  ext i; fin_cases i <;> simp [rot90Vec2_def]

@[simp] theorem norm_rot90Vec2 (x : Vec2) : ‖rot90Vec2 x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]
  simp only [rot90Vec2_zero_coord, rot90Vec2_one_coord, neg_sq]; ring

theorem inner_rot90Vec2_self (x : Vec2) : ⟪x, rot90Vec2 x⟫_ℝ = 0 := by
  rw [inner_eq_coord_sum, rot90Vec2_zero_coord, rot90Vec2_one_coord]; ring

theorem inner_rot90Vec2_eq_det (p q : Vec2) :
    ⟪p, rot90Vec2 q⟫_ℝ = -(p 0 * q 1 - q 0 * p 1) := by
  rw [inner_eq_coord_sum, rot90Vec2_zero_coord, rot90Vec2_one_coord]; ring

/-- Open triangle `mathring{T} = interior T.closedInterior` in `Vec2`. -/
def openTriangle (T : Affine.Triangle ℝ Vec2) : Set Vec2 := interior T.closedInterior

theorem openTriangle_def (T : Affine.Triangle ℝ Vec2) :
    openTriangle T = interior T.closedInterior := rfl

theorem isOpen_openTriangle (T : Affine.Triangle ℝ Vec2) : IsOpen (openTriangle T) :=
  isOpen_interior

theorem openTriangle_subset_closedInterior (T : Affine.Triangle ℝ Vec2) :
    openTriangle T ⊆ T.closedInterior := interior_subset

/-- `i`-th opposite closed edge segment `[v_{i+1}, v_{i+2}]` of `T : Affine.Triangle ℝ Vec2`. -/
def triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : Set Vec2 :=
  segment ℝ (T.points (i + 1)) (T.points (i + 2))

theorem triangleEdge_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge T i = segment ℝ (T.points (i + 1)) (T.points (i + 2)) := rfl

/-- Length `|e_i(T)| = ‖T.points (i + 2) - T.points (i + 1)‖` of the `i`-th opposite edge. -/
def triangleEdgeLength (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  ‖T.points (i + 2) - T.points (i + 1)‖

theorem triangleEdgeLength_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdgeLength T i = ‖T.points (i + 2) - T.points (i + 1)‖ := rfl

/-- Every edge of a planar triangle has strictly positive length. -/
theorem triangleEdgeLength_pos (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    0 < triangleEdgeLength T i := by
  rw [triangleEdgeLength_def, norm_pos_iff, sub_ne_zero]
  exact T.independent.injective.ne (by fin_cases i <;> decide)

theorem triangleEdgeLength_ne_zero (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdgeLength T i ≠ 0 := (triangleEdgeLength_pos T i).ne'

/-- Opposite edge segments `triangleEdge T i` are pairwise distinct for `i : Fin 3`. -/
theorem triangleEdge_injective (T : Affine.Triangle ℝ Vec2) :
    Function.Injective (triangleEdge T) := by
  intro i j hij
  by_contra hne
  have hmem : T.points i ∈ triangleEdge T j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | (rw [triangleEdge_def]; exact left_mem_segment ℝ _ _)
      | (rw [triangleEdge_def]; exact right_mem_segment ℝ _ _)
  have hmem' : T.points i ∈ (T.faceOpposite i).closedInterior := by
    rw [← hij] at hmem
    have hrange : Set.range (T.faceOpposite i).points =
        {T.points (i + 1), T.points (i + 2)} := by
      ext y
      rw [T.range_faceOpposite_points, Set.mem_image]
      fin_cases i <;>
        exact ⟨by rintro ⟨x, hx, rfl⟩; fin_cases x <;> simp at hx ⊢,
          by rintro (rfl | rfl) <;> [exact ⟨_, by decide, rfl⟩; exact ⟨_, by decide, rfl⟩]⟩
    rw [← (T.faceOpposite i).convexHull_eq_closedInterior, hrange, convexHull_pair]
    exact hmem
  exact (T.point_mem_closedInterior_faceOpposite_iff.mp hmem') rfl

/-- Outward unit normal `ν_{T, i}` to the `i`-th edge `e_i(T)` of `T`. -/
def triangleNormal (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : Vec2 :=
  (-(Real.sign (triangleSignedArea T)) / triangleEdgeLength T i) •
    rot90Vec2 (T.points (i + 2) - T.points (i + 1))

theorem triangleNormal_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleNormal T i = (-(Real.sign (triangleSignedArea T)) / triangleEdgeLength T i) •
      rot90Vec2 (T.points (i + 2) - T.points (i + 1)) := rfl

/-- Half-space offset `c_{T, i} = ⟪T.points (i + 1), triangleNormal T i⟫` of the `i`-th edge. -/
def triangleOffset (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  ⟪T.points (i + 1), triangleNormal T i⟫_ℝ

theorem triangleOffset_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleOffset T i = ⟪T.points (i + 1), triangleNormal T i⟫_ℝ := rfl

/-- Standard unit right triangle `T̂ = ((0, 0), (1, 0), (0, 1))` in `Vec2`. -/
def refTriangle : Affine.Triangle ℝ Vec2 where
  points := ![vec2 0 0, vec2 1 0, vec2 0 1]
  independent := by
    rw [affineIndependent_iff_triangleSignedAreaPts_ne_zero, triangleSignedAreaPts_def]; norm_num

@[simp] theorem refTriangle_points_zero : refTriangle.points 0 = vec2 0 0 := rfl

@[simp] theorem refTriangle_points_one : refTriangle.points 1 = vec2 1 0 := rfl

@[simp] theorem refTriangle_points_two : refTriangle.points 2 = vec2 0 1 := rfl

@[simp] theorem triangleSignedArea_refTriangle : triangleSignedArea refTriangle = 1 / 2 := by
  rw [triangleSignedArea_def, triangleSignedAreaPts_def]; norm_num

@[simp] theorem triangleArea_refTriangle : triangleArea refTriangle = 1 / 2 := by
  rw [triangleArea_def, triangleSignedArea_refTriangle]; norm_num

private lemma triangleEdgeLength_refTriangle (i : Fin 3) :
    triangleEdgeLength refTriangle i = ![Real.sqrt 2, 1, 1] i := by
  fin_cases i
  · rw [triangleEdgeLength_def]; refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by norm_num), norm_sq_eq_coord_sum]; norm_num [refTriangle]
  · rw [triangleEdgeLength_def]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_coord_sum]; norm_num [refTriangle]
  · rw [triangleEdgeLength_def]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_eq_coord_sum]; norm_num [refTriangle]

/-- Exact outward unit normals of `refTriangle` match `refNormal` from `ReferenceSobolev`. -/
theorem triangleNormal_refTriangle :
    triangleNormal refTriangle = ![vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2), vec2 (-1) 0,
      vec2 0 (-1)] := by
  have hsgn : Real.sign (triangleSignedArea refTriangle) = 1 := by
    rw [triangleSignedArea_refTriangle]; exact Real.sign_of_pos (by norm_num)
  ext i k; fin_cases i
  · change triangleNormal refTriangle 0 k = vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) k
    rw [triangleNormal_def, hsgn, triangleEdgeLength_refTriangle 0]
    fin_cases k <;> simp [rot90Vec2_def] <;> ring
  · change triangleNormal refTriangle 1 k = vec2 (-1) 0 k
    rw [triangleNormal_def, hsgn, triangleEdgeLength_refTriangle 1]
    fin_cases k <;> simp [rot90Vec2_def]
  · change triangleNormal refTriangle 2 k = vec2 0 (-1) k
    rw [triangleNormal_def, hsgn, triangleEdgeLength_refTriangle 2]
    fin_cases k <;> simp [rot90Vec2_def]

theorem triangleNormal_refTriangle_eq_refNormal : triangleNormal refTriangle = refNormal := by
  rw [triangleNormal_refTriangle, refNormal_def]

/-- Exact half-space offsets of `refTriangle` match `refOffset` from `ReferenceSobolev`. -/
theorem triangleOffset_refTriangle :
    triangleOffset refTriangle = ![1 / Real.sqrt 2, 0, 0] := by
  ext i; rw [triangleOffset_def, triangleNormal_refTriangle]; fin_cases i <;> simp [inner_vec2]

theorem triangleOffset_refTriangle_eq_refOffset : triangleOffset refTriangle = refOffset := by
  rw [triangleOffset_refTriangle, refOffset_def]

/-- Canonical affine chart `Φ_T : Vec2 ≃ᵃ[ℝ] Vec2` mapping `(0, 0) ↦ v_0`, `(1, 0) ↦ v_1`,
`(0, 1) ↦ v_2`. -/
def triangleChart (T : Affine.Triangle ℝ Vec2) : Vec2 ≃ᵃ[ℝ] Vec2 :=
  let b := basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) (V := Vec2)
    ![T.points 1 - T.points 0, T.points 2 - T.points 0]
    (by
      have hind := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
      have heq : ![T.points 1 - T.points 0, T.points 2 - T.points 0] =
          (fun j : {x : Fin 3 // x ≠ 0} ↦ T.points j -ᵥ T.points 0) ∘
            finSuccAboveEquiv (0 : Fin 3) := by
        ext j k; fin_cases j <;> rfl
      rw [heq, linearIndependent_equiv]; exact hind)
    (by simp)
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans b.equivFun.symm).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (T.points 0))

theorem triangleChart_apply (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleChart T x =
      T.points 0 + x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0) := by
  have hind : LinearIndependent ℝ ![T.points 1 - T.points 0, T.points 2 - T.points 0] := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
    have heq : ![T.points 1 - T.points 0, T.points 2 - T.points 0] =
        (fun j : {x : Fin 3 // x ≠ 0} ↦ T.points j -ᵥ T.points 0) ∘
          finSuccAboveEquiv (0 : Fin 3) := by
      ext j k; fin_cases j <;> rfl
    rw [heq, linearIndependent_equiv]; exact h1
  let b := basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) (V := Vec2)
    ![T.points 1 - T.points 0, T.points 2 - T.points 0] hind (by simp)
  have hdef : triangleChart T x = (b.equivFun.symm (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) x)) +ᵥ
      T.points 0 := rfl
  rw [hdef, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, WithLp.linearEquiv_apply,
    vadd_eq_add]
  have h0 : b 0 = T.points 1 - T.points 0 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
      ![T.points 1 - T.points 0, T.points 2 - T.points 0] hind (by simp)) 0
  have h1 : b 1 = T.points 2 - T.points 0 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
      ![T.points 1 - T.points 0, T.points 2 - T.points 0] hind (by simp)) 1
  rw [h0, h1]
  change (x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0)) + T.points 0 = _
  abel

theorem triangleChart_zero (T : Affine.Triangle ℝ Vec2) :
    triangleChart T (vec2 0 0) = T.points 0 := by simp [triangleChart_apply]

@[simp] theorem triangleChart_e1 (T : Affine.Triangle ℝ Vec2) :
    triangleChart T (vec2 1 0) = T.points 1 := by simp [triangleChart_apply]

@[simp] theorem triangleChart_e2 (T : Affine.Triangle ℝ Vec2) :
    triangleChart T (vec2 0 1) = T.points 2 := by simp [triangleChart_apply]

theorem triangleChart_points (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleChart T (refTriangle.points i) = T.points i := by
  fin_cases i
  · exact triangleChart_zero T
  · exact triangleChart_e1 T
  · exact triangleChart_e2 T

theorem triangleChart_linear_apply (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    (triangleChart T).linear x =
      x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0) := by
  have h := (triangleChart T).map_vadd (0 : Vec2) x
  have h0 : triangleChart T 0 = T.points 0 := by simpa using triangleChart_zero T
  rw [vadd_eq_add, vadd_eq_add, h0] at h
  have h1 : (triangleChart T) (x + 0) = (triangleChart T) x := by rw [add_zero]
  rw [h1, triangleChart_apply] at h
  have := congrArg (· - T.points 0) h
  simpa [add_assoc] using this.symm

/-- Determinant identity `det(B_T) = 2 * triangleSignedArea T` for the canonical affine chart. -/
theorem det_triangleChart_linear (T : Affine.Triangle ℝ Vec2) :
    LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) = 2 * triangleSignedArea T := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hrepr : ∀ (y : Vec2) (k : Fin 2), (b.repr y) k = y k := fun y k ↦
    EuclideanSpace.basisFun_repr (Fin 2) ℝ y k
  have hb0 : b 0 = vec2 1 0 := by
    change (EuclideanSpace.basisFun (Fin 2) ℝ) 0 = vec2 1 0
    rw [EuclideanSpace.basisFun_apply]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hb1 : b 1 = vec2 0 1 := by
    change (EuclideanSpace.basisFun (Fin 2) ℝ) 1 = vec2 0 1
    rw [EuclideanSpace.basisFun_apply]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hcol : ∀ (j k : Fin 2) (v : Vec2), b j = v →
      LinearMap.toMatrix b b ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2) k j =
        ((triangleChart T).linear v) k := fun j k v hbv ↦ by
    rw [LinearMap.toMatrix_apply, hrepr, hbv]; rfl
  have h00 := hcol 0 0 (vec2 1 0) hb0
  have h10 := hcol 0 1 (vec2 1 0) hb0
  have h01 := hcol 1 0 (vec2 0 1) hb1
  have h11 := hcol 1 1 (vec2 0 1) hb1
  rw [Matrix.det_fin_two, h00, h10, h01, h11, triangleChart_linear_apply,
    triangleChart_linear_apply]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero,
    vec2_one, one_mul, zero_mul, add_zero, zero_add, triangleSignedArea_def,
    triangleSignedAreaPts_def]
  ring

theorem abs_det_triangleChart_linear (T : Affine.Triangle ℝ Vec2) :
    |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| = 2 * triangleArea T := by
  rw [det_triangleChart_linear, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), triangleArea_def]

/-- Mesh diameter `h_T = diam(T.closedInterior)` of a planar triangle `T`. -/
def triangleDiam (T : Affine.Triangle ℝ Vec2) : ℝ := Metric.diam T.closedInterior

theorem triangleDiam_def (T : Affine.Triangle ℝ Vec2) :
    triangleDiam T = Metric.diam T.closedInterior := rfl

/-- Exact formula `h_T = max_{i ∈ Fin 3} triangleEdgeLength T i` for the triangle diameter. -/
theorem triangleDiam_eq_sup_edgeLength (T : Affine.Triangle ℝ Vec2) :
    triangleDiam T = Finset.univ.sup' Finset.univ_nonempty (triangleEdgeLength T) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (triangleEdgeLength T)
  have hM_nonneg : 0 ≤ M := (triangleEdgeLength_pos T 0).le.trans
    (Finset.le_sup' (triangleEdgeLength T) (Finset.mem_univ 0))
  have hdist_pts : ∀ i j : Fin 3, dist (T.points i) (T.points j) ≤ M := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hM_nonneg
    · have hk : ∃ k : Fin 3, dist (T.points i) (T.points j) = triangleEdgeLength T k := by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij |
            exact ⟨2, by rw [triangleEdgeLength_def, dist_comm, dist_eq_norm]; rfl⟩ |
            exact ⟨2, by rw [triangleEdgeLength_def, dist_eq_norm]; rfl⟩ |
            exact ⟨1, by rw [triangleEdgeLength_def, dist_eq_norm]; rfl⟩ |
            exact ⟨1, by rw [triangleEdgeLength_def, dist_comm, dist_eq_norm]; rfl⟩ |
            exact ⟨0, by rw [triangleEdgeLength_def, dist_comm, dist_eq_norm]; rfl⟩ |
            exact ⟨0, by rw [triangleEdgeLength_def, dist_eq_norm]; rfl⟩
      exact hk.choose_spec ▸ Finset.le_sup' (triangleEdgeLength T) (Finset.mem_univ hk.choose)
  have hle : triangleDiam T ≤ M := by
    rw [triangleDiam_def]
    refine Metric.diam_le_of_forall_dist_le hM_nonneg fun x hx y hy ↦ ?_
    have hball_y : T.closedInterior ⊆ Metric.closedBall y M := by
      rw [← T.convexHull_eq_closedInterior]
      refine convexHull_min ?_ (convex_closedBall y M)
      rintro _ ⟨i, rfl⟩; rw [Metric.mem_closedBall]
      have hsub : T.closedInterior ⊆ Metric.closedBall (T.points i) M := by
        rw [← T.convexHull_eq_closedInterior]
        refine convexHull_min ?_ (convex_closedBall (T.points i) M)
        rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_comm]; exact hdist_pts i j
      rw [dist_comm]; exact hsub hy
    exact Metric.mem_closedBall.mp (hball_y hx)
  have hge : M ≤ triangleDiam T := Finset.sup'_le _ _ fun i _ ↦ by
    rw [triangleEdgeLength_def, ← dist_eq_norm, triangleDiam_def]
    have hbdd : IsBounded T.closedInterior := by
      rw [← T.convexHull_eq_closedInterior]
      exact ((Set.finite_range T.points).isCompact_convexHull ℝ).isBounded
    exact Metric.dist_le_diam_of_mem hbdd (T.point_mem_closedInterior (i + 2))
      (T.point_mem_closedInterior (i + 1))
  exact le_antisymm hle hge

theorem triangleEdgeLength_le_triangleDiam (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdgeLength T i ≤ triangleDiam T := by
  rw [triangleDiam_eq_sup_edgeLength]
  exact Finset.le_sup' (triangleEdgeLength T) (Finset.mem_univ i)

theorem triangleDiam_pos (T : Affine.Triangle ℝ Vec2) : 0 < triangleDiam T :=
  (triangleEdgeLength_pos T 0).trans_le (triangleEdgeLength_le_triangleDiam T 0)

theorem triangleDiam_ne_zero (T : Affine.Triangle ℝ Vec2) : triangleDiam T ≠ 0 :=
  (triangleDiam_pos T).ne'

/-- Perimeter `∑ i, triangleEdgeLength T i` of a planar triangle `T`. -/
def trianglePerimeter (T : Affine.Triangle ℝ Vec2) : ℝ := ∑ i : Fin 3, triangleEdgeLength T i

theorem trianglePerimeter_def (T : Affine.Triangle ℝ Vec2) :
    trianglePerimeter T = ∑ i : Fin 3, triangleEdgeLength T i := rfl

theorem trianglePerimeter_pos (T : Affine.Triangle ℝ Vec2) : 0 < trianglePerimeter T := by
  rw [trianglePerimeter_def, Fin.sum_univ_three]
  linarith [triangleEdgeLength_pos T 0, triangleEdgeLength_pos T 1, triangleEdgeLength_pos T 2]

/-- Incenter `x_in(T) = (∑ i, |e_i| • v_i) / ∑ i, |e_i|` of a planar triangle `T`. -/
def triangleIncenter (T : Affine.Triangle ℝ Vec2) : Vec2 :=
  (trianglePerimeter T)⁻¹ • ∑ i : Fin 3, triangleEdgeLength T i • T.points i

theorem triangleIncenter_def (T : Affine.Triangle ℝ Vec2) :
    triangleIncenter T =
      (trianglePerimeter T)⁻¹ • ∑ i : Fin 3, triangleEdgeLength T i • T.points i := rfl

/-- Inradius `ρ_T = 2 |T| / ∑ i, |e_i|` of a planar triangle `T`. -/
def triangleInradius (T : Affine.Triangle ℝ Vec2) : ℝ := (2 * triangleArea T) / trianglePerimeter T

theorem triangleInradius_def (T : Affine.Triangle ℝ Vec2) :
    triangleInradius T = (2 * triangleArea T) / trianglePerimeter T := rfl

theorem triangleInradius_pos (T : Affine.Triangle ℝ Vec2) : 0 < triangleInradius T :=
  div_pos (mul_pos (by norm_num) (triangleArea_pos T)) (trianglePerimeter_pos T)

/-- Scale-invariant `σ`-shape-regularity predicate: `0 < σ` and `h_T ≤ σ * ρ_T`. -/
def IsShapeRegularTriangle (σ : ℝ) (T : Affine.Triangle ℝ Vec2) : Prop :=
  0 < σ ∧ triangleDiam T ≤ σ * triangleInradius T

theorem isShapeRegularTriangle_def (σ : ℝ) (T : Affine.Triangle ℝ Vec2) :
    IsShapeRegularTriangle σ T ↔ 0 < σ ∧ triangleDiam T ≤ σ * triangleInradius T := Iff.rfl

@[simp, grind =] theorem isShapeRegularTriangle_iff (σ : ℝ) (T : Affine.Triangle ℝ Vec2) :
    IsShapeRegularTriangle σ T ↔ 0 < σ ∧ triangleDiam T ≤ σ * triangleInradius T := Iff.rfl

end PlanarTriangleGeometry

/-! ### 2. Polyhedral Identifications and 1D Hausdorff Segment Integral Formula -/

section PolyhedralGeometry

private lemma det_edge_eq_two_mul_signedArea (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    (T.points (i + 1) 0 - T.points i 0) * (T.points (i + 2) 1 - T.points (i + 1) 1) -
      (T.points (i + 2) 0 - T.points (i + 1) 0) * (T.points (i + 1) 1 - T.points i 1) =
      2 * triangleSignedArea T := by
  rw [triangleSignedArea_def, triangleSignedAreaPts_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] <;> ring

theorem inner_sub_triangleNormal_eq_zero (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    ⟪T.points (i + 2) - T.points (i + 1), triangleNormal T i⟫_ℝ = 0 := by
  rw [triangleNormal_def, real_inner_smul_right, inner_rot90Vec2_self, mul_zero]

theorem inner_point_succ_two_triangleNormal (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    ⟪T.points (i + 2), triangleNormal T i⟫_ℝ = triangleOffset T i := by
  have h := inner_sub_triangleNormal_eq_zero T i
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.trans (triangleOffset_def T i).symm

/-- Each outward normal `triangleNormal T i` of a planar triangle has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_triangleNormal (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    ‖triangleNormal T i‖ = 1 := by
  have hlen : triangleEdgeLength T i = ‖T.points (i + 2) - T.points (i + 1)‖ :=
    triangleEdgeLength_def T i
  rw [triangleNormal_def, norm_smul, norm_rot90Vec2, ← hlen, Real.norm_eq_abs,
    abs_div, abs_neg, abs_of_pos (triangleEdgeLength_pos T i), div_mul_cancel₀ _
      (triangleEdgeLength_ne_zero T i)]
  rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

theorem triangleNormal_ne_zero (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleNormal T i ≠ 0 := by
  intro h; have hn := norm_triangleNormal T i; rw [h, norm_zero] at hn; norm_num at hn

/-- Altitude `d_{T, i} = 2 |T| / |e_i(T)| > 0` equals `c_{T, i} - ⟪v_i, ν_{T, i}⟫`. -/
theorem triangleOffset_sub_inner_vertex (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleOffset T i - ⟪T.points i, triangleNormal T i⟫_ℝ =
      (2 * triangleArea T) / triangleEdgeLength T i := by
  have hsgn_mul : Real.sign (triangleSignedArea T) * triangleSignedArea T = triangleArea T := by
    rw [triangleArea_def]
    rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [triangleOffset_def, ← inner_sub_left, triangleNormal_def, real_inner_smul_right,
    inner_rot90Vec2_eq_det]
  have hdet_eq := det_edge_eq_two_mul_signedArea T i
  simp only [PiLp.sub_apply]
  have halg : (-(Real.sign (triangleSignedArea T)) / triangleEdgeLength T i) *
      -((T.points (i + 1) 0 - T.points i 0) * (T.points (i + 2) 1 - T.points (i + 1) 1) -
        (T.points (i + 2) 0 - T.points (i + 1) 0) * (T.points (i + 1) 1 - T.points i 1)) =
      2 * (Real.sign (triangleSignedArea T) * triangleSignedArea T) / triangleEdgeLength T i := by
    rw [hdet_eq]; ring
  rw [halg, hsgn_mul]

/-- Barycentric affine-slack identity: for any `w : Fin 3 → ℝ` with `∑ j, w j = 1`,
`c_{T, i} - ⟪∑ j, w j • v_j, ν_{T, i}⟫ = (2 * |T| / |e_i|) * w i`. -/
theorem triangleOffset_sub_inner_affineCombination (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {w : Fin 3 → ℝ} (hw : ∑ j : Fin 3, w j = 1) :
    triangleOffset T i -
        ⟪Finset.univ.affineCombination ℝ T.points w, triangleNormal T i⟫_ℝ =
      ((2 * triangleArea T) / triangleEdgeLength T i) * w i := by
  have hcomb : Finset.univ.affineCombination ℝ T.points w =
      w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]
  have hc : triangleOffset T i = (w 0 + w 1 + w 2) * triangleOffset T i := by
    rw [Fin.sum_univ_three] at hw; rw [hw, one_mul]
  rw [hcomb, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  have hpt : ∀ j : Fin 3, triangleOffset T i - ⟪T.points j, triangleNormal T i⟫_ℝ =
      if j = i then (2 * triangleArea T) / triangleEdgeLength T i else 0 := fun j ↦ by
    rcases show j = i ∨ j = i + 1 ∨ j = i + 2 by fin_cases i <;> fin_cases j <;> decide with
      h | h | h
    · rw [h]; simp only [↓reduceIte]; exact triangleOffset_sub_inner_vertex T i
    · rw [h, ite_eq_right_iff.mpr (fun h' ↦ by fin_cases i <;> cases h'), sub_eq_zero]
      exact (triangleOffset_def T i).symm
    · rw [h, ite_eq_right_iff.mpr (fun h' ↦ by fin_cases i <;> cases h'), sub_eq_zero]
      exact (inner_point_succ_two_triangleNormal T i).symm
  calc triangleOffset T i -
        (w 0 * ⟪T.points 0, triangleNormal T i⟫_ℝ +
         w 1 * ⟪T.points 1, triangleNormal T i⟫_ℝ +
         w 2 * ⟪T.points 2, triangleNormal T i⟫_ℝ)
      = w 0 * (triangleOffset T i - ⟪T.points 0, triangleNormal T i⟫_ℝ) +
        w 1 * (triangleOffset T i - ⟪T.points 1, triangleNormal T i⟫_ℝ) +
        w 2 * (triangleOffset T i - ⟪T.points 2, triangleNormal T i⟫_ℝ) := by
          nth_rw 1 [hc]; ring
    _ = ∑ j : Fin 3, w j * (triangleOffset T i - ⟪T.points j, triangleNormal T i⟫_ℝ) := by
          rw [Fin.sum_univ_three]
    _ = ∑ j : Fin 3, w j *
          (if j = i then (2 * triangleArea T) / triangleEdgeLength T i else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hpt j]
    _ = ((2 * triangleArea T) / triangleEdgeLength T i) * w i := by simp [mul_comm]

private lemma exists_affineCombination_triangle (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ∃ w : Fin 3 → ℝ, ∑ j : Fin 3, w j = 1 ∧
      Finset.univ.affineCombination ℝ T.points w = x := by
  let y : Vec2 := (triangleChart T).symm x
  let w : Fin 3 → ℝ := ![1 - y 0 - y 1, y 0, y 1]
  have hw_sum : ∑ j : Fin 3, w j = 1 := by
    rw [Fin.sum_univ_three]; change (1 - y 0 - y 1) + y 0 + y 1 = 1; ring
  refine ⟨w, hw_sum, ?_⟩
  have hcomb : Finset.univ.affineCombination ℝ T.points w =
      w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [Fin.sum_univ_three]
  rw [hcomb]
  have hx : triangleChart T y = x := AffineEquiv.apply_symm_apply (triangleChart T) x
  rw [triangleChart_apply] at hx
  calc w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2
      = (1 - y 0 - y 1) • T.points 0 + y 0 • T.points 1 + y 1 • T.points 2 := rfl
    _ = T.points 0 + y 0 • (T.points 1 - T.points 0) + y 1 • (T.points 2 - T.points 0) := by
        module
    _ = x := hx

/-- Closed triangle `T.closedInterior` equals `TauCeti.closedPolyhedron (triangleNormal T)
(triangleOffset T)`. -/
theorem closedInterior_eq_closedPolyhedron (T : Affine.Triangle ℝ Vec2) :
    T.closedInterior = TauCeti.closedPolyhedron (triangleNormal T) (triangleOffset T) := by
  ext x; obtain ⟨w, hw, rfl⟩ := exists_affineCombination_triangle T x
  rw [T.affineCombination_mem_closedInterior_iff hw, TauCeti.mem_closedPolyhedron_iff]
  have hd_pos : ∀ i : Fin 3, 0 < (2 * triangleArea T) / triangleEdgeLength T i := fun i ↦
    div_pos (mul_pos (by norm_num) (triangleArea_pos T)) (triangleEdgeLength_pos T i)
  have hsum_eq : ∀ i : Fin 3, w i = 1 - ∑ j ∈ Finset.univ.erase i, w j := fun i ↦ by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
  refine ⟨fun hmem i ↦ by
    have hpos := mul_nonneg (hd_pos i).le (hmem i).1
    rw [← triangleOffset_sub_inner_affineCombination T i hw] at hpos; linarith, fun hle i ↦ ?_⟩
  have hw_nonneg : ∀ j : Fin 3, 0 ≤ w j := fun j ↦ nonneg_of_mul_nonneg_right
    (by linarith [hle j, triangleOffset_sub_inner_affineCombination T j hw]) (hd_pos j)
  exact ⟨hw_nonneg i, by
    rw [hsum_eq i]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦ hw_nonneg j]⟩

/-- Open triangle `openTriangle T = interior T.closedInterior` equals
`TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)`. -/
theorem openTriangle_eq_openPolyhedron (T : Affine.Triangle ℝ Vec2) :
    openTriangle T = TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T) := by
  rw [openTriangle_def, closedInterior_eq_closedPolyhedron,
    TauCeti.interior_closedPolyhedron (triangleNormal_ne_zero T) (triangleOffset T)]

/-- `openTriangle T` coincides with `T.interior` (`Affine.Simplex.interior`). -/
theorem openTriangle_eq_simplex_interior (T : Affine.Triangle ℝ Vec2) :
    openTriangle T = T.interior := by
  rw [openTriangle_eq_openPolyhedron]; ext x
  obtain ⟨w, hw, rfl⟩ := exists_affineCombination_triangle T x
  rw [TauCeti.mem_openPolyhedron_iff, T.affineCombination_mem_interior_iff hw]
  have hd_pos : ∀ i : Fin 3, 0 < (2 * triangleArea T) / triangleEdgeLength T i := fun i ↦
    div_pos (mul_pos (by norm_num) (triangleArea_pos T)) (triangleEdgeLength_pos T i)
  have hsum_eq : ∀ i : Fin 3, w i = 1 - ∑ j ∈ Finset.univ.erase i, w j := fun i ↦ by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
  refine ⟨fun hlt i ↦ ?_, fun hmem i ↦ by
    have hpos := mul_pos (hd_pos i) (hmem i).1
    rw [← triangleOffset_sub_inner_affineCombination T i hw] at hpos; linarith⟩
  have hw_pos : ∀ j : Fin 3, 0 < w j := fun j ↦ pos_of_mul_pos_right
    (by linarith [hlt j, triangleOffset_sub_inner_affineCombination T j hw]) (hd_pos j).le
  have hne : (Finset.univ.erase i : Finset (Fin 3)).Nonempty := by
    fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  exact ⟨hw_pos i, by rw [hsum_eq i]; linarith [Finset.sum_pos (fun j _ ↦ hw_pos j) hne]⟩

theorem nonempty_openTriangle (T : Affine.Triangle ℝ Vec2) : (openTriangle T).Nonempty := by
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hw : ∑ j : Fin 3, w j = 1 := by simp only [w, Fin.sum_univ_three]; norm_num
  refine ⟨Finset.univ.affineCombination ℝ T.points w, ?_⟩
  rw [openTriangle_eq_simplex_interior, T.affineCombination_mem_interior_iff hw]
  intro i; simp only [w, Set.mem_Ioo]; norm_num

/-- `openTriangle T` bundled as `TopologicalSpace.Opens Vec2`. -/
abbrev openTriangleOpens (T : Affine.Triangle ℝ Vec2) : Opens Vec2 :=
  ⟨openTriangle T, isOpen_openTriangle T⟩

theorem isBounded_closedInterior_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  exact ((Set.finite_range T.points).isCompact_convexHull ℝ).isBounded

theorem isBounded_openTriangle (T : Affine.Triangle ℝ Vec2) : IsBounded (openTriangle T) :=
  (isBounded_closedInterior_triangle T).subset (openTriangle_subset_closedInterior T)

/-- Topological closure of `openTriangle T` equals `T.closedInterior`. -/
theorem closure_openTriangle (T : Affine.Triangle ℝ Vec2) :
    closure (openTriangle T) = T.closedInterior := by
  rw [openTriangle_eq_openPolyhedron, closedInterior_eq_closedPolyhedron]
  exact TauCeti.closure_openPolyhedron_eq_closedPolyhedron
    (openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T)

/-- Polyhedral boundary facet `TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i`
coincides with the closed edge segment `triangleEdge T i`. -/
theorem polyhedronFacet_triangle_eq_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i = triangleEdge T i := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, ← closedInterior_eq_closedPolyhedron]
  ext x
  obtain ⟨w, hw, rfl⟩ := exists_affineCombination_triangle T x
  rw [mem_inter_iff, T.affineCombination_mem_closedInterior_iff hw,
    TauCeti.mem_polyhedronHyperplane_iff]
  have hd_pos : 0 < (2 * triangleArea T) / triangleEdgeLength T i :=
    div_pos (mul_pos (by norm_num) (triangleArea_pos T)) (triangleEdgeLength_pos T i)
  have hsub := triangleOffset_sub_inner_affineCombination T i hw
  have hface_iff : Finset.univ.affineCombination ℝ T.points w ∈ triangleEdge T i ↔
      (∀ j : Fin 3, w j ∈ Icc (0 : ℝ) 1) ∧ w i = 0 := by
    have hrange : Set.range (T.faceOpposite i).points =
        {T.points (i + 1), T.points (i + 2)} := by
      ext y
      rw [T.range_faceOpposite_points, Set.mem_image]
      fin_cases i <;>
        exact ⟨by rintro ⟨z, hz, rfl⟩; fin_cases z <;> simp at hz ⊢,
          by rintro (rfl | rfl) <;> [exact ⟨_, by decide, rfl⟩; exact ⟨_, by decide, rfl⟩]⟩
    have hed : triangleEdge T i = (T.faceOpposite i).closedInterior := by
      rw [triangleEdge_def, ← convexHull_pair, ← hrange,
        (T.faceOpposite i).convexHull_eq_closedInterior]
    rw [hed, Affine.Simplex.faceOpposite,
      T.affineCombination_mem_closedInterior_face_iff_mem_Icc (by fin_cases i <;> decide) hw]
    constructor
    · rintro ⟨hmem, hnot⟩
      have hwi : w i = 0 := hnot i (by simp)
      refine ⟨fun j ↦ ?_, hwi⟩
      by_cases hji : j = i
      · subst hji; rw [hwi]; simp
      · exact hmem j (by simp [hji])
    · rintro ⟨hmem, hwi⟩
      refine ⟨fun j _ ↦ hmem j, fun j hj ↦ ?_⟩
      have hji : j = i := by simpa using hj
      exact hji ▸ hwi
  rw [hface_iff]
  constructor
  · rintro ⟨hmem, hinner⟩
    refine ⟨hmem, (mul_eq_zero.mp (by linarith)).resolve_left hd_pos.ne'⟩
  · rintro ⟨hmem, hwi⟩
    refine ⟨hmem, ?_⟩
    rw [hwi, mul_zero] at hsub; linarith

/-- The three outward unit normals `triangleNormal T i` are pairwise distinct. -/
theorem pairwise_ne_triangleNormal (T : Affine.Triangle ℝ Vec2) :
    Pairwise fun i j ↦ triangleNormal T i ≠ triangleNormal T j := by
  intro i j hij hEq
  have hpar : ⟪T.points (j + 2) - T.points (j + 1), triangleNormal T i⟫_ℝ = 0 := by
    rw [hEq]; exact inner_sub_triangleNormal_eq_zero T j
  let e := T.points (i + 2) - T.points (i + 1)
  let f := T.points (j + 2) - T.points (j + 1)
  have hs : -(Real.sign (triangleSignedArea T)) / triangleEdgeLength T i ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.mpr ?_) (triangleEdgeLength_ne_zero T i)
    rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hdet : f 0 * e 1 - e 0 * f 1 = 0 := by
    rw [triangleNormal_def, real_inner_smul_right] at hpar
    have hrot : ⟪f, rot90Vec2 e⟫_ℝ = 0 := (mul_eq_zero.mp hpar).resolve_left hs
    rw [inner_rot90Vec2_eq_det] at hrot; linarith
  have hdet_nz : 2 * triangleSignedArea T ≠ 0 :=
    mul_ne_zero two_ne_zero (triangleSignedArea_ne_zero T)
  have h2a := det_edge_eq_two_mul_signedArea T 0
  rw [show (0 + 1 : Fin 3) = 1 by rfl, show (0 + 2 : Fin 3) = 2 by rfl] at h2a
  have hcheck : ∀ (A B C : ℝ), A = 2 * triangleSignedArea T → B = 0 →
      (A + B = 0 ∨ A - B = 0) → False := by
    rintro A B C hA hB (h | h) <;> exact hdet_nz (by linarith)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inl (by ring))
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inr (by ring))
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inr (by ring))
  · exact absurd rfl hij
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inl (by ring))
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inl (by ring))
  · exact hcheck _ _ (0 : ℝ) h2a (by simpa [e, f, Fin.reduceAdd] using hdet) (Or.inr (by ring))
  · exact absurd rfl hij

/-- The intersection `triangleEdge T i ∩ triangleEdge T j` of distinct edges has
`μHE[1]`-measure zero. -/
theorem euclideanHausdorffMeasure_triangleEdge_inter_eq_zero (T : Affine.Triangle ℝ Vec2)
    {i j : Fin 3} (hij : i ≠ j) :
    (μHE[1] : Measure Vec2) (triangleEdge T i ∩ triangleEdge T j) = 0 := by
  rw [← polyhedronFacet_triangle_eq_triangleEdge T i,
    ← polyhedronFacet_triangle_eq_triangleEdge T j]
  have hfinrank : finrank ℝ Vec2 - 1 = 1 := by rw [finrank_euclideanSpace_fin]
  refine measure_mono_null ?_ (hfinrank ▸ TauCeti.euclideanHausdorffMeasure_polyhedronRidge_eq_zero
    (norm_triangleNormal T) (pairwise_ne_triangleNormal T) (triangleOffset T) hij)
  intro x ⟨⟨hfr, hi⟩, ⟨_, hj⟩⟩
  exact ⟨⟨hfr, hi⟩, hj⟩

/-- `triangleChart T '' (refOpenPolyhedron : Set Vec2) = openTriangle T`. -/
theorem triangleChart_image_refOpenPolyhedron (T : Affine.Triangle ℝ Vec2) :
    triangleChart T '' (refOpenPolyhedron : Set Vec2) = openTriangle T := by
  let f : Vec2 →ᵃ[ℝ] Vec2 := (triangleChart T).toAffineMap
  have hfinj : Function.Injective f := (triangleChart T).injective
  have href_map : refTriangle.map f hfinj = T := by ext i : 1; exact triangleChart_points T i
  have himg : f '' refTriangle.interior = (refTriangle.map f hfinj).interior :=
    (refTriangle.interior_map (f := f) hfinj).symm
  rw [coe_refOpenPolyhedron, ← triangleNormal_refTriangle_eq_refNormal,
    ← triangleOffset_refTriangle_eq_refOffset, ← openTriangle_eq_openPolyhedron,
    openTriangle_eq_simplex_interior, openTriangle_eq_simplex_interior]
  change f '' refTriangle.interior = T.interior; rw [himg, href_map]

/-- `triangleChart T '' TauCeti.closedPolyhedron refNormal refOffset = T.closedInterior`. -/
theorem triangleChart_image_refClosedPolyhedron (T : Affine.Triangle ℝ Vec2) :
    triangleChart T '' TauCeti.closedPolyhedron refNormal refOffset = T.closedInterior := by
  let f : Vec2 →ᵃ[ℝ] Vec2 := (triangleChart T).toAffineMap
  have hfinj : Function.Injective f := (triangleChart T).injective
  have href_map : refTriangle.map f hfinj = T := by ext i : 1; exact triangleChart_points T i
  have himg : f '' refTriangle.closedInterior = (refTriangle.map f hfinj).closedInterior :=
    (refTriangle.closedInterior_map (f := f) hfinj).symm
  rw [← triangleNormal_refTriangle_eq_refNormal, ← triangleOffset_refTriangle_eq_refOffset,
    ← closedInterior_eq_closedPolyhedron]
  change f '' refTriangle.closedInterior = T.closedInterior; rw [himg, href_map]

/-- Exact Lebesgue area of the open reference triangle:
`volume (refOpenPolyhedron : Set Vec2) = 1 / 2`. -/
theorem volume_refOpenPolyhedron :
    (volume : Measure Vec2) (refOpenPolyhedron : Set Vec2) = ENNReal.ofReal (1 / 2) := by
  let φ : Vec2 ≃ᵃⁱ[ℝ] Vec2 :=
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ (vec2 1 1))
  have hφ : ∀ x : Vec2, φ x = vec2 (1 - x 0) (1 - x 1) := fun x ↦ by
    ext i; fin_cases i <;> simp [φ, sub_eq_add_neg, add_comm]
  let lower : Set Vec2 := refOpenPolyhedron
  let upper : Set Vec2 := φ '' lower
  let diag : Set Vec2 := {x ∈ unitSquareOpen | x 0 + x 1 = 1}
  have hpart : unitSquareOpen = lower ∪ upper ∪ diag := by
    ext x
    simp only [mem_union, lower, upper, diag, SetLike.mem_coe, mem_refOpenPolyhedron_iff,
      mem_image, mem_ofPred_eq, mem_unitSquareOpen_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      rcases lt_trichotomy (x 0 + x 1) 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h0l, h1l, hlt⟩)
      · exact Or.inr ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, heq⟩
      · refine Or.inl (Or.inr ⟨vec2 (1 - x 0) (1 - x 1), ⟨by change 0 < 1 - x 0; linarith,
          by change 0 < 1 - x 1; linarith, by change (1 - x 0) + (1 - x 1) < 1; linarith⟩,
          by rw [hφ]; ext i; fin_cases i <;> simp⟩)
    · rintro ((⟨h0, h1, hs⟩ | ⟨y, ⟨h0, h1, hs⟩, rfl⟩) | ⟨hsq, _⟩)
      · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
      · rw [hφ]; change (0 < 1 - y 0 ∧ 1 - y 0 < 1) ∧ (0 < 1 - y 1 ∧ 1 - y 1 < 1)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact hsq
  have hdisj1 : Disjoint lower upper := Set.disjoint_left.mpr fun x hx ⟨y, hy, hxy⟩ ↦ by
    rw [SetLike.mem_coe, mem_refOpenPolyhedron_iff] at hx hy; rw [← hxy, hφ] at hx
    change 0 < 1 - y 0 ∧ 0 < 1 - y 1 ∧ (1 - y 0) + (1 - y 1) < 1 at hx; linarith [hy.2.2]
  have hdiag_null : (volume : Measure Vec2) diag = 0 := by
    let H : AffineSubspace ℝ Vec2 :=
      AffineSubspace.mk' (vec2 1 0) (Submodule.span ℝ {vec2 1 (-1)})
    have hsub : diag ⊆ (H : Set Vec2) := fun x hx ↦ by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
      exact ⟨x 0 - 1, by ext i; fin_cases i <;> simp [sub_eq_add_neg]; linarith [hx.2]⟩
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have h0 : (0 : Vec2) ∈ H := htop.symm ▸ trivial
      rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at h0
      obtain ⟨c, hc⟩ := h0
      have hc0 := congrArg (fun u : Vec2 ↦ u 0) hc; have hc1 := congrArg (fun u : Vec2 ↦ u 1) hc
      simp at hc0 hc1; linarith
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)
  have hlower_meas : MeasurableSet lower := refOpenPolyhedron.isOpen.measurableSet
  have hupper_meas : MeasurableSet upper :=
    φ.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hlower_meas
  have hvol_eq : (volume : Measure Vec2) upper = (volume : Measure Vec2) lower := by
    let ψ : Vec2 ≃L[ℝ] Vec2 := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.neg ℝ)
    have himg : upper = (fun x ↦ vec2 1 1 + x) '' (ψ '' lower) := by
      ext y; simp only [upper, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨ψ x, ⟨x, hx, rfl⟩, by ext i; fin_cases i <;> simp [ψ, hφ, sub_eq_add_neg]⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by ext i; fin_cases i <;> simp [ψ, hφ, sub_eq_add_neg]⟩
    rw [himg, image_add_left, measure_preimage_add]
    have hneg_det : |LinearMap.det (ψ : Vec2 →ₗ[ℝ] Vec2)| = 1 := by
      have hlin : (ψ : Vec2 →ₗ[ℝ] Vec2) = (-1 : ℝ) • LinearMap.id := by ext x i; simp [ψ]
      rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      norm_num
    rw [Measure.addHaar_image_continuousLinearEquiv volume ψ lower, hneg_det, ENNReal.ofReal_one,
      one_mul]
  have hsum : (volume : Measure Vec2) lower + volume lower = 1 := by
    have hvol_unit : (volume : Measure Vec2) (lower ∪ upper) = volume unitSquareOpen :=
      le_antisymm (by rw [hpart]; exact measure_mono subset_union_left)
        (by calc volume unitSquareOpen = volume ((lower ∪ upper) ∪ diag) := by rw [← hpart]
          _ ≤ volume (lower ∪ upper) + volume diag := measure_union_le _ _
          _ = volume (lower ∪ upper) := by rw [hdiag_null, add_zero])
    calc (volume : Measure Vec2) lower + volume lower = volume lower + volume upper := by
          rw [← hvol_eq]
      _ = volume (lower ∪ upper) := (measure_union hdisj1 hupper_meas).symm
      _ = volume unitSquareOpen := hvol_unit
      _ = 1 := volume_unitSquareOpen
  have hfin : (volume : Measure Vec2) lower ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at hsum; exact ENNReal.top_ne_one hsum
  have htwo : 2 * ((volume : Measure Vec2) lower).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at this; linarith
  rw [← ENNReal.ofReal_toReal hfin,
    show ((volume : Measure Vec2) lower).toReal = 1 / 2 by linarith]

/-- Exact Lebesgue area of `openTriangle T`:
`volume (openTriangle T) = ENNReal.ofReal (triangleArea T)`. -/
@[simp] theorem volume_openTriangle (T : Affine.Triangle ℝ Vec2) :
    (volume : Measure Vec2) (openTriangle T) = ENNReal.ofReal (triangleArea T) := by
  rw [← triangleChart_image_refOpenPolyhedron T,
    Measure.addHaar_image_affineEquiv volume (triangleChart T),
    abs_det_triangleChart_linear, volume_refOpenPolyhedron,
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (triangleArea_nonneg T))]
  congr 1; ring

/-- Exact Lebesgue area of `T.closedInterior`:
`volume T.closedInterior = ENNReal.ofReal (triangleArea T)`. -/
@[simp] theorem volume_closedInterior_triangle (T : Affine.Triangle ℝ Vec2) :
    (volume : Measure Vec2) T.closedInterior = ENNReal.ofReal (triangleArea T) := by
  have hdiff : (volume : Measure Vec2) (T.closedInterior \ openTriangle T) = 0 := by
    rw [← closure_openTriangle T, ← (isOpen_openTriangle T).frontier_eq,
      openTriangle_eq_openPolyhedron, TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet]
    refine measure_iUnion_null fun i ↦ ?_
    let H : AffineSubspace ℝ Vec2 :=
      AffineSubspace.mk' (triangleOffset T i • triangleNormal T i) (ℝ ∙ triangleNormal T i)ᗮ
    have hsub : TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i ⊆ (H : Set Vec2) :=
      fun x hx ↦ by
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
          Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_triangleNormal T i, one_pow, mul_one, hx.2, sub_self]
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hv : triangleOffset T i • triangleNormal T i + triangleNormal T i ∈ H :=
        htop.symm ▸ trivial
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq,
        norm_triangleNormal T i] at hv; norm_num at hv
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)
  have hle : (volume : Measure Vec2) T.closedInterior ≤ volume (openTriangle T) :=
    calc (volume : Measure Vec2) T.closedInterior
        ≤ volume (openTriangle T ∪ (T.closedInterior \ openTriangle T)) :=
          measure_mono (fun x hx ↦ by
            by_cases hx' : x ∈ openTriangle T
            · exact Or.inl hx'
            · exact Or.inr ⟨hx, hx'⟩)
      _ ≤ volume (openTriangle T) + volume (T.closedInterior \ openTriangle T) :=
          measure_union_le _ _
      _ = volume (openTriangle T) := by rw [hdiff, add_zero]
  exact le_antisymm (hle.trans_eq (volume_openTriangle T))
    ((volume_openTriangle T).symm.trans_le (measure_mono (openTriangle_subset_closedInterior T)))

private lemma hasFDerivAt_segmentParam (a b : Vec2) (t : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ (1 - s) • a + s • b)
      (ContinuousLinearMap.toSpanSingleton ℝ (b - a)) t := by
  have hlin : (fun s : ℝ ↦ (1 - s) • a + s • b) =
      (fun s : ℝ ↦ a + (ContinuousLinearMap.toSpanSingleton ℝ (b - a)) s) := by
    ext s i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.sub_apply]
    ring
  rw [hlin]
  exact ((ContinuousLinearMap.toSpanSingleton ℝ (b - a)).hasFDerivAt).const_add a

private lemma segmentParam_injOn {a b : Vec2} (hab : a ≠ b) :
    InjOn (fun t : ℝ ↦ (1 - t) • a + t • b) (Icc (0 : ℝ) 1) := fun s₁ _ s₂ _ h ↦ by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hs : (s₁ - s₂) • (b - a) = 0 := by
    have hf1 : ((1 - s₁) • a + s₁ • b) - ((1 - s₂) • a + s₂ • b) = (s₁ - s₂) • (b - a) := by
      module
    have hsub : ((1 - s₁) • a + s₁ • b) - ((1 - s₂) • a + s₂ • b) = 0 := sub_eq_zero.mpr h
    exact hf1 ▸ hsub
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hba)

private lemma segmentParam_deriv_inj {a b : Vec2} (hab : a ≠ b) :
    Function.Injective (ContinuousLinearMap.toSpanSingleton ℝ (b - a)) := fun s₁ s₂ h ↦ by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hs : (s₁ - s₂) • (b - a) = 0 := by
    have : (s₁ • (b - a)) - (s₂ • (b - a)) = 0 := sub_eq_zero.mpr h
    simpa [sub_smul] using this
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hba)

/-- **1D Hausdorff Segment Integration Formula**: for any distinct endpoints `a ≠ b` in `Vec2`
and any `g : Vec2 → G` into a real Banach space,
`∫ x in segment ℝ a b, g x ∂μHE[1] = ‖b - a‖ • ∫ t in (0 : ℝ)..1, g ((1 - t) • a + t • b)`. -/
theorem setIntegral_segment_euclideanHausdorffMeasure_one {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (a b : Vec2) (hab : a ≠ b) (g : Vec2 → G) :
    ∫ x in segment ℝ a b, g x ∂(μHE[1] : Measure Vec2) =
      ‖b - a‖ • ∫ t in (0 : ℝ)..1, g ((1 - t) • a + t • b) := by
  let f : ℝ → Vec2 := fun t ↦ (1 - t) • a + t • b
  have hf_img : f '' Icc (0 : ℝ) 1 = segment ℝ a b := (segment_eq_image ℝ a b).symm
  have hnormDet : ∀ t : ℝ, (fderiv ℝ f t).toLinearMap.normDet = ‖b - a‖ := fun t ↦ by
    rw [(hasFDerivAt_segmentParam a b t).fderiv, LinearMap.normDet_eq_norm_apply_one]
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (b - a) 1‖ = ‖b - a‖
    simp
  rw [← hf_img, ← Module.finrank_self ℝ,
    TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Icc
      (fun t _ ↦ (hasFDerivAt_segmentParam a b t).differentiableAt)
      (fun t _ ↦ by rw [(hasFDerivAt_segmentParam a b t).fderiv]; exact segmentParam_deriv_inj hab)
      (segmentParam_injOn hab) g,
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hnormDet t],
    integral_smul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

/-- **1D Hausdorff measure of a segment**:
`(μHE[1] : Measure Vec2) (segment ℝ a b) = ENNReal.ofReal ‖b - a‖` for any `a, b : Vec2`. -/
@[simp] theorem euclideanHausdorffMeasure_one_segment (a b : Vec2) :
    (μHE[1] : Measure Vec2) (segment ℝ a b) = ENNReal.ofReal ‖b - a‖ := by
  by_cases hab : a = b
  · subst hab
    have : NullSingletonClass (μH[(1 : ℝ)] : Measure Vec2) :=
      Measure.nullSingletonClass_hausdorff Vec2 one_pos
    simp [Measure.euclideanHausdorffMeasure_def]
  · let f : ℝ → Vec2 := fun t ↦ (1 - t) • a + t • b
    have hf_img : f '' Icc (0 : ℝ) 1 = segment ℝ a b := (segment_eq_image ℝ a b).symm
    have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      (U := ℝ) (V := Vec2) measurableSet_Icc
      (fun t _ ↦ (hasFDerivAt_segmentParam a b t).differentiableAt)
      (fun t _ ↦ by rw [(hasFDerivAt_segmentParam a b t).fderiv]; exact segmentParam_deriv_inj hab)
      (segmentParam_injOn hab)
    have hnormDet : ∀ t : ℝ, (fderiv ℝ f t).toLinearMap.normDet = ‖b - a‖ := fun t ↦ by
      rw [(hasFDerivAt_segmentParam a b t).fderiv, LinearMap.normDet_eq_norm_apply_one]
      change ‖ContinuousLinearMap.toSpanSingleton ℝ (b - a) 1‖ = ‖b - a‖
      simp
    rw [hf_img, Module.finrank_self] at harea
    rw [← harea]
    have hcongr : (∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal ((fderiv ℝ f t).toLinearMap.normDet)) =
        ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ‖b - a‖ :=
      setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hnormDet t]
    rw [hcongr, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Length of each opposite edge `triangleEdge T i` equals
`ENNReal.ofReal (triangleEdgeLength T i)`. -/
@[simp] theorem euclideanHausdorffMeasure_one_triangleEdge (T : Affine.Triangle ℝ Vec2)
    (i : Fin 3) :
    (μHE[1] : Measure Vec2) (triangleEdge T i) = ENNReal.ofReal (triangleEdgeLength T i) := by
  rw [triangleEdge_def, euclideanHausdorffMeasure_one_segment, triangleEdgeLength_def]

end PolyhedralGeometry

/-! ### 3. Shape-Regularity Bounds and Uniform-Mesh Witness -/

section ShapeRegularity

/-- Exact distance from the incenter `triangleIncenter T` to every boundary hyperplane is `ρ_T`. -/
theorem triangleOffset_sub_inner_incenter (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleOffset T i - ⟪triangleIncenter T, triangleNormal T i⟫_ℝ = triangleInradius T := by
  let P : ℝ := trianglePerimeter T
  let w : Fin 3 → ℝ := fun j ↦ triangleEdgeLength T j / P
  have hw_sum : ∑ j : Fin 3, w j = 1 := by
    rw [← Finset.sum_div, ← trianglePerimeter_def]; exact div_self (trianglePerimeter_pos T).ne'
  have hinc : triangleIncenter T = Finset.univ.affineCombination ℝ T.points w := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, w, div_eq_inv_mul, mul_smul,
      ← Finset.smul_sum, triangleIncenter_def, P]
  rw [hinc, triangleOffset_sub_inner_affineCombination T i hw_sum, triangleInradius_def]
  dsimp only [w, P]
  field_simp [(triangleEdgeLength_pos T i).ne', (trianglePerimeter_pos T).ne']

/-- The closed ball of radius `triangleInradius T` centered at `triangleIncenter T` lies inside
`T.closedInterior`. -/
theorem closedBall_incenter_subset_closedInterior (T : Affine.Triangle ℝ Vec2) :
    Metric.closedBall (triangleIncenter T) (triangleInradius T) ⊆ T.closedInterior := by
  rw [closedInterior_eq_closedPolyhedron]
  intro x hx i
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hcs : ⟪x - triangleIncenter T, triangleNormal T i⟫_ℝ ≤
      ‖x - triangleIncenter T‖ * ‖triangleNormal T i‖ := real_inner_le_norm _ _
  rw [norm_triangleNormal T i, mul_one, inner_sub_left] at hcs
  linarith [triangleOffset_sub_inner_incenter T i]

/-- Unconditional geometric bound `2 * triangleInradius T ≤ triangleDiam T` (`ρ_T ≤ h_T / 2`). -/
theorem two_mul_triangleInradius_le_triangleDiam (T : Affine.Triangle ℝ Vec2) :
    2 * triangleInradius T ≤ triangleDiam T := by
  let r := triangleInradius T; let c := triangleIncenter T; let ν := triangleNormal T 0
  have hν : ‖ν‖ = 1 := norm_triangleNormal T 0
  have hp : c + r • ν ∈ T.closedInterior := closedBall_incenter_subset_closedInterior T (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (triangleInradius_pos T).le])
  have hm : c - r • ν ∈ T.closedInterior := closedBall_incenter_subset_closedInterior T (by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (triangleInradius_pos T).le])
  have hdist : dist (c + r • ν) (c - r • ν) = 2 * r := by
    rw [dist_eq_norm, show (c + r • ν) - (c - r • ν) = (2 * r) • ν by module, norm_smul, hν,
      mul_one, Real.norm_of_nonneg (mul_nonneg zero_le_two (triangleInradius_pos T).le)]
  rw [← hdist, triangleDiam_def]
  exact Metric.dist_le_diam_of_mem (isBounded_closedInterior_triangle T) hp hm

/-- Unconditional shape-regularity lower bound `2 ≤ σ` whenever `IsShapeRegularTriangle σ T`. -/
theorem IsShapeRegularTriangle.two_le {σ : ℝ} {T : Affine.Triangle ℝ Vec2}
    (hreg : IsShapeRegularTriangle σ T) : 2 ≤ σ := by
  nlinarith [two_mul_triangleInradius_le_triangleDiam T, hreg.2, triangleInradius_pos T]

/-- Unconditional perimeter lower bound `2 * triangleDiam T ≤ trianglePerimeter T`. -/
theorem two_mul_triangleDiam_le_trianglePerimeter (T : Affine.Triangle ℝ Vec2) :
    2 * triangleDiam T ≤ trianglePerimeter T := by
  have htwo : ∀ k : Fin 3, 2 * triangleEdgeLength T k ≤ trianglePerimeter T := fun k ↦ by
    have htri : triangleEdgeLength T k ≤
        triangleEdgeLength T (k + 1) + triangleEdgeLength T (k + 2) := by
      rw [triangleEdgeLength_def, triangleEdgeLength_def, triangleEdgeLength_def]
      have hvec : T.points (k + 2) - T.points (k + 1) =
          (T.points (k + 2) - T.points k) + (T.points k - T.points (k + 1)) := by abel
      have hnorm_sum : ‖T.points (k + 2) - T.points k‖ + ‖T.points k - T.points (k + 1)‖ =
          ‖T.points (k + 1 + 2) - T.points (k + 1 + 1)‖ +
            ‖T.points (k + 2 + 2) - T.points (k + 2 + 1)‖ := by
        rw [show k + 1 + 2 = k by fin_cases k <;> decide,
          show k + 1 + 1 = k + 2 by fin_cases k <;> decide,
          show k + 2 + 2 = k + 1 by fin_cases k <;> decide,
          show k + 2 + 1 = k by fin_cases k <;> decide,
          norm_sub_rev (T.points (k + 2)) (T.points k),
          norm_sub_rev (T.points k) (T.points (k + 1))]
      have hle : ‖T.points (k + 2) - T.points (k + 1)‖ ≤
          ‖T.points (k + 2) - T.points k‖ + ‖T.points k - T.points (k + 1)‖ := by
        rw [hvec]; exact norm_add_le _ _
      exact hle.trans_eq hnorm_sum
    have hsum : trianglePerimeter T = triangleEdgeLength T k +
        triangleEdgeLength T (k + 1) + triangleEdgeLength T (k + 2) := by
      rw [trianglePerimeter_def, Fin.sum_univ_three]
      fin_cases k <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] <;> ring
    linarith
  rw [triangleDiam_eq_sup_edgeLength]
  have hle : Finset.univ.sup' Finset.univ_nonempty (triangleEdgeLength T) ≤
      trianglePerimeter T / 2 := Finset.sup'_le _ _ fun k _ ↦ by linarith [htwo k]
  linarith

private lemma two_mul_area_le_edge_mul_diam (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    2 * triangleArea T ≤ triangleEdgeLength T i * triangleDiam T := by
  have halt := triangleOffset_sub_inner_vertex T i
  have hcs : ⟪T.points (i + 1) - T.points i, triangleNormal T i⟫_ℝ ≤
      ‖T.points (i + 1) - T.points i‖ * ‖triangleNormal T i‖ := real_inner_le_norm _ _
  rw [norm_triangleNormal T i, mul_one, inner_sub_left, ← triangleOffset_def T i] at hcs
  have hdist : ‖T.points (i + 1) - T.points i‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior_triangle T)
      (T.point_mem_closedInterior (i + 1)) (T.point_mem_closedInterior i)
  have hdiv : (2 * triangleArea T) / triangleEdgeLength T i ≤ triangleDiam T :=
    halt ▸ hcs.trans hdist
  have hmul := (div_le_iff₀ (triangleEdgeLength_pos T i)).mp hdiv
  linarith [mul_comm (triangleDiam T) (triangleEdgeLength T i)]

/-- Under `IsShapeRegularTriangle σ T`, every edge length is bounded below by `(2 / σ) * h_T`:
`(2 / σ) * triangleDiam T ≤ triangleEdgeLength T i`. -/
theorem IsShapeRegularTriangle.two_div_mul_triangleDiam_le_edgeLength {σ : ℝ}
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T) (i : Fin 3) :
    (2 / σ) * triangleDiam T ≤ triangleEdgeLength T i := by
  have hperim_ne : trianglePerimeter T ≠ 0 := (trianglePerimeter_pos T).ne'
  have harea_ge : triangleDiam T * trianglePerimeter T ≤ 2 * σ * triangleArea T := by
    have hmul := mul_le_mul_of_nonneg_right (triangleInradius_def T ▸ hreg.2)
      (trianglePerimeter_pos T).le
    rw [show σ * ((2 * triangleArea T) / trianglePerimeter T) * trianglePerimeter T =
      2 * σ * triangleArea T by field_simp [hperim_ne]] at hmul
    exact hmul
  have h1 : 2 * triangleDiam T ^ 2 ≤ σ * triangleEdgeLength T i * triangleDiam T := by
    calc 2 * triangleDiam T ^ 2 = triangleDiam T * (2 * triangleDiam T) := by ring
      _ ≤ triangleDiam T * trianglePerimeter T :=
          mul_le_mul_of_nonneg_left (two_mul_triangleDiam_le_trianglePerimeter T)
            (triangleDiam_pos T).le
      _ ≤ 2 * σ * triangleArea T := harea_ge
      _ = σ * (2 * triangleArea T) := by ring
      _ ≤ σ * (triangleEdgeLength T i * triangleDiam T) :=
          mul_le_mul_of_nonneg_left (two_mul_area_le_edge_mul_diam T i) hreg.1.le
      _ = σ * triangleEdgeLength T i * triangleDiam T := by ring
  have h2 : 2 * triangleDiam T ≤ σ * triangleEdgeLength T i := by nlinarith [triangleDiam_pos T]
  rw [div_mul_eq_mul_div, div_le_iff₀ hreg.1]; linarith [mul_comm (triangleEdgeLength T i) σ]

/-- Under `IsShapeRegularTriangle σ T`, the area satisfies the lower bound
`(triangleDiam T) ^ 2 / σ ≤ triangleArea T`. -/
theorem IsShapeRegularTriangle.triangleDiam_sq_div_le_triangleArea {σ : ℝ}
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T) :
    triangleDiam T ^ 2 / σ ≤ triangleArea T := by
  have hperim_ne : trianglePerimeter T ≠ 0 := (trianglePerimeter_pos T).ne'
  have harea_ge : triangleDiam T * trianglePerimeter T ≤ 2 * σ * triangleArea T := by
    have hmul := mul_le_mul_of_nonneg_right (triangleInradius_def T ▸ hreg.2)
      (trianglePerimeter_pos T).le
    rw [show σ * ((2 * triangleArea T) / trianglePerimeter T) * trianglePerimeter T =
      2 * σ * triangleArea T by field_simp [hperim_ne]] at hmul
    exact hmul
  have h2 : 2 * triangleDiam T ^ 2 ≤ 2 * σ * triangleArea T := by
    calc 2 * triangleDiam T ^ 2 = triangleDiam T * (2 * triangleDiam T) := by ring
      _ ≤ triangleDiam T * trianglePerimeter T :=
          mul_le_mul_of_nonneg_left (two_mul_triangleDiam_le_trianglePerimeter T)
            (triangleDiam_pos T).le
      _ ≤ 2 * σ * triangleArea T := harea_ge
  rw [div_le_iff₀ hreg.1]; linarith [mul_comm (triangleArea T) σ]

/-- Isodiametric / base-altitude upper bound on triangle area:
`triangleArea T ≤ (Real.sqrt 3 / 4) * triangleDiam T ^ 2`. -/
theorem triangleArea_le_sqrt_three_div_four_mul_triangleDiam_sq
    (T : Affine.Triangle ℝ Vec2) :
    triangleArea T ≤ (Real.sqrt 3 / 4) * triangleDiam T ^ 2 := by
  let a : Vec2 := T.points 1 - T.points 0
  let b : Vec2 := T.points 2 - T.points 0
  have hbdd := isBounded_closedInterior_triangle T
  have ha : ‖a‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 1) (T.point_mem_closedInterior 0)
  have hb : ‖b‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 2) (T.point_mem_closedInterior 0)
  have hab : ‖a - b‖ ≤ triangleDiam T := by
    rw [show a - b = T.points 1 - T.points 2 by simp [a, b], ← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 1) (T.point_mem_closedInterior 2)
  have h2det : 4 * triangleArea T = 2 * |a 0 * b 1 - b 0 * a 1| := by
    rw [triangleArea_def, triangleSignedArea_def, triangleSignedAreaPts_def]
    have hdiv : |((a 0 * b 1 - b 0 * a 1) / 2)| = |a 0 * b 1 - b 0 * a 1| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change 4 * |((a 0 * b 1 - b 0 * a 1) / 2)| = _; rw [hdiv]; ring
  have hdet_sq : (a 0 * b 1 - b 0 * a 1) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
    rw [norm_sq_eq_coord_sum, norm_sq_eq_coord_sum, inner_eq_coord_sum]; ring
  have hinner_ge : ⟪a, b⟫_ℝ ≥ (‖a‖ ^ 2 + ‖b‖ ^ 2 - triangleDiam T ^ 2) / 2 := by
    have hsq : ‖a - b‖ ^ 2 ≤ triangleDiam T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
    rw [norm_sub_sq_real] at hsq; linarith
  have hsq_bound : 16 * triangleArea T ^ 2 ≤ 3 * triangleDiam T ^ 4 := by
    have h1 : 16 * triangleArea T ^ 2 = 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2) := by
      have hsq : (4 * triangleArea T) ^ 2 = 4 * (a 0 * b 1 - b 0 * a 1) ^ 2 := by
        rw [h2det, mul_pow, sq_abs]; ring
      rw [hdet_sq] at hsq; linarith
    by_cases hneg : ⟪a, b⟫_ℝ ≤ 0
    · have hsum_le : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ triangleDiam T ^ 2 := by
        have hsq : ‖a - b‖ ^ 2 ≤ triangleDiam T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
        rw [norm_sub_sq_real] at hsq; linarith
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), sq_nonneg ⟪a, b⟫_ℝ, sq_nonneg (triangleDiam T)]
    · by_cases hmid : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 - triangleDiam T ^ 2
      · have hsq_in : ((‖a‖ ^ 2 + ‖b‖ ^ 2 - triangleDiam T ^ 2) / 2) ^ 2 ≤ ⟪a, b⟫_ℝ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hinner_ge 2
        have h4 : 16 * triangleArea T ^ 2 ≤
            2 * triangleDiam T ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) - (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 -
              triangleDiam T ^ 4 := by
          have : 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2 - triangleDiam T ^ 2) ^ 2 =
              2 * triangleDiam T ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) - (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 -
                triangleDiam T ^ 4 := by ring
          linarith
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2,
          sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), sq_nonneg (triangleDiam T)]
      · have hsum_lt : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ triangleDiam T ^ 2 := by linarith
        nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), sq_nonneg ⟪a, b⟫_ℝ, sq_nonneg (triangleDiam T)]
  have hrhs : ((Real.sqrt 3 / 4) * triangleDiam T ^ 2) ^ 2 = (3 * triangleDiam T ^ 4) / 16 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [triangleArea_nonneg T]

/-- Operator norm bound `‖B_T‖ ≤ √2 * h_T` on the linear part of `triangleChart T`. -/
theorem opNorm_triangleChart_linear_le (T : Affine.Triangle ℝ Vec2) :
    ‖(triangleChart T).linear.toContinuousLinearMap‖ ≤ Real.sqrt 2 * triangleDiam T := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [triangleDiam_pos T]) fun x ↦ ?_
  have hbdd := isBounded_closedInterior_triangle T
  have h1 : ‖T.points 1 - T.points 0‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 1) (T.point_mem_closedInterior 0)
  have h2 : ‖T.points 2 - T.points 0‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 2) (T.point_mem_closedInterior 0)
  have hxsum : |x 0| + |x 1| ≤ Real.sqrt 2 * ‖x‖ := by
    have hsq : (|x 0| + |x 1|) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      rw [norm_sq_eq_coord_sum, ← sq_abs (x 0), ← sq_abs (x 1)]
      nlinarith [sq_nonneg (|x 0| - |x 1|)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
  calc ‖(triangleChart T).linear.toContinuousLinearMap x‖
      = ‖x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0)‖ :=
        congrArg norm (triangleChart_linear_apply T x)
    _ ≤ ‖x 0 • (T.points 1 - T.points 0)‖ + ‖x 1 • (T.points 2 - T.points 0)‖ := norm_add_le _ _
    _ = |x 0| * ‖T.points 1 - T.points 0‖ + |x 1| * ‖T.points 2 - T.points 0‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |x 0| * triangleDiam T + |x 1| * triangleDiam T := by gcongr
    _ = (|x 0| + |x 1|) * triangleDiam T := by ring
    _ ≤ (Real.sqrt 2 * ‖x‖) * triangleDiam T := by gcongr; exact (triangleDiam_pos T).le
    _ = (Real.sqrt 2 * triangleDiam T) * ‖x‖ := by ring

/-- Inverse operator norm bound `‖B_T⁻¹‖ ≤ (√2 * h_T) / (2 * |T|)` on `(triangleChart T).symm`. -/
theorem opNorm_triangleChart_symm_linear_le (T : Affine.Triangle ℝ Vec2) :
    ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ≤
      (Real.sqrt 2 * triangleDiam T) / (2 * triangleArea T) := by
  have h2area_pos : 0 < 2 * triangleArea T := mul_pos two_pos (triangleArea_pos T)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [triangleDiam_pos T]) fun y ↦ ?_
  set x : Vec2 := (triangleChart T).symm.linear y
  have hxy : (triangleChart T).linear x = y := (triangleChart T).linear.apply_symm_apply y
  let u₁ : Vec2 := T.points 1 - T.points 0
  let u₂ : Vec2 := T.points 2 - T.points 0
  have hbdd := isBounded_closedInterior_triangle T
  have hu₁ : ‖u₁‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 1) (T.point_mem_closedInterior 0)
  have hu₂ : ‖u₂‖ ≤ triangleDiam T := by
    rw [← dist_eq_norm, triangleDiam_def]
    exact Metric.dist_le_diam_of_mem hbdd
      (T.point_mem_closedInterior 2) (T.point_mem_closedInterior 0)
  have hy_eq : y = x 0 • u₁ + x 1 • u₂ := by rw [← hxy, triangleChart_linear_apply]
  have hy0 : y 0 = x 0 * u₁ 0 + x 1 * u₂ 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Vec2 ↦ v 0) hy_eq
  have hy1 : y 1 = x 0 * u₁ 1 + x 1 * u₂ 1 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Vec2 ↦ v 1) hy_eq
  let D : ℝ := u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1
  have hD_abs : |D| = 2 * triangleArea T := by
    rw [triangleArea_def, triangleSignedArea_def, triangleSignedAreaPts_def]
    have hD2 : D / 2 = (((T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1)) -
        ((T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1))) / 2 := rfl
    have hdiv : |D / 2| = |D| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← hD2, hdiv]; ring
  have hDx0 : D * x 0 = u₂ 1 * y 0 - u₂ 0 * y 1 := by rw [hy0, hy1]; dsimp only [D]; ring
  have hDx1 : D * x 1 = u₁ 0 * y 1 - u₁ 1 * y 0 := by rw [hy0, hy1]; dsimp only [D]; ring
  have hx0_norm : (D * x 0) ^ 2 ≤ ‖u₂‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [hDx0, norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]
    nlinarith [sq_nonneg (u₂ 0 * y 0 + u₂ 1 * y 1)]
  have hx1_norm : (D * x 1) ^ 2 ≤ ‖u₁‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [hDx1, norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]
    nlinarith [sq_nonneg (u₁ 0 * y 0 + u₁ 1 * y 1)]
  have hx_sq : (2 * triangleArea T) ^ 2 * ‖x‖ ^ 2 ≤ 2 * triangleDiam T ^ 2 * ‖y‖ ^ 2 := by
    have hD_sq : D ^ 2 = (2 * triangleArea T) ^ 2 := by rw [← sq_abs D, hD_abs]
    have hu₁_sq : ‖u₁‖ ^ 2 ≤ triangleDiam T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₁ 2
    have hu₂_sq : ‖u₂‖ ^ 2 ≤ triangleDiam T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₂ 2
    calc (2 * triangleArea T) ^ 2 * ‖x‖ ^ 2 = D ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
          rw [hD_sq, norm_sq_eq_coord_sum]
      _ = (D * x 0) ^ 2 + (D * x 1) ^ 2 := by ring
      _ ≤ ‖u₂‖ ^ 2 * ‖y‖ ^ 2 + ‖u₁‖ ^ 2 * ‖y‖ ^ 2 := add_le_add hx0_norm hx1_norm
      _ ≤ triangleDiam T ^ 2 * ‖y‖ ^ 2 + triangleDiam T ^ 2 * ‖y‖ ^ 2 := by gcongr
      _ = 2 * triangleDiam T ^ 2 * ‖y‖ ^ 2 := by ring
  have hrhs_sq : ((Real.sqrt 2 * triangleDiam T) / (2 * triangleArea T) * ‖y‖) ^ 2 =
      (2 * triangleDiam T ^ 2 * ‖y‖ ^ 2) / (2 * triangleArea T) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine le_of_sq_le_sq ?_ (by positivity [triangleDiam_pos T])
  rw [hrhs_sq, le_div_iff₀ (pow_pos h2area_pos 2)]
  change ‖x‖ ^ 2 * (2 * triangleArea T) ^ 2 ≤ 2 * triangleDiam T ^ 2 * ‖y‖ ^ 2
  linarith [mul_comm (‖x‖ ^ 2) ((2 * triangleArea T) ^ 2)]

/-- Under `IsShapeRegularTriangle σ T`, `‖B_T⁻¹‖ ≤ σ / (√2 * h_T)`
(`‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ≤ σ / (Real.sqrt 2 * triangleDiam T)`). -/
theorem IsShapeRegularTriangle.opNorm_triangleChart_symm_linear_le {σ : ℝ}
    {T : Affine.Triangle ℝ Vec2} (hreg : IsShapeRegularTriangle σ T) :
    ‖(triangleChart T).symm.linear.toContinuousLinearMap‖ ≤ σ / (Real.sqrt 2 * triangleDiam T) := by
  refine (FiniteElement.SimplicialSobolev.opNorm_triangleChart_symm_linear_le T).trans ?_
  have harea := hreg.triangleDiam_sq_div_le_triangleArea
  have hdiam_pos : 0 < triangleDiam T := triangleDiam_pos T
  have h2area : 2 * triangleDiam T ^ 2 / σ ≤ 2 * triangleArea T := by
    calc 2 * triangleDiam T ^ 2 / σ = 2 * (triangleDiam T ^ 2 / σ) := by ring
      _ ≤ 2 * triangleArea T := by linarith
  have hpos_lo : 0 < 2 * triangleDiam T ^ 2 / σ := by positivity [hreg.1]
  have hdiv : (Real.sqrt 2 * triangleDiam T) / (2 * triangleArea T) ≤
      (Real.sqrt 2 * triangleDiam T) / (2 * triangleDiam T ^ 2 / σ) :=
    div_le_div_of_nonneg_left (by positivity) hpos_lo h2area
  refine hdiv.trans_eq ?_
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne : triangleDiam T ≠ 0 := hdiam_pos.ne'
  have hσ : σ ≠ 0 := hreg.1.ne'
  field_simp [hs2, hne, hσ]
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- **Uniform-triangulation shape-regularity witness**: every triangle `T ∈ uniformTriMesh N hN`
is `5`-shape-regular (`IsShapeRegularTriangle 5 T`, since `h_T / ρ_T = 2 + 2√2 < 5`). -/
theorem isShapeRegularTriangle_uniformTriMesh (N : ℕ) (hN : 0 < N)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ uniformTriMesh N hN) :
    IsShapeRegularTriangle 5 T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsgn_lower : ∀ (i j : Fin N),
      triangleSignedArea (lowerTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := fun i j ↦ by
    rw [triangleSignedArea_def, triangleSignedAreaPts_def, lowerTri_points_zero,
      lowerTri_points_one, lowerTri_points_two]
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring
  have hsgn_upper : ∀ (i j : Fin N),
      triangleSignedArea (upperTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := fun i j ↦ by
    rw [triangleSignedArea_def, triangleSignedAreaPts_def, upperTri_points_zero,
      upperTri_points_one, upperTri_points_two]
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring
  have hcore : ∀ (A : Affine.Triangle ℝ Vec2), triangleDiam A = Real.sqrt 2 / N →
      triangleArea A = 1 / (2 * (N : ℝ) ^ 2) → trianglePerimeter A = (2 + Real.sqrt 2) / N →
      IsShapeRegularTriangle 5 A := fun A hdiam harea hperim ↦ by
    refine ⟨by norm_num, ?_⟩
    rw [hdiam, triangleInradius_def, harea, hperim,
      show 2 * (1 / (2 * (N : ℝ) ^ 2)) = 1 / (N : ℝ) ^ 2 by field_simp [hNne],
      show 5 * (1 / (N : ℝ) ^ 2 / ((2 + Real.sqrt 2) / N)) = 5 / ((2 + Real.sqrt 2) * N) by
        field_simp [hNne], div_le_div_iff₀ hNpos (by positivity)]
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul : Real.sqrt 2 * (2 + Real.sqrt 2) = 2 * Real.sqrt 2 + 2 := by
      rw [mul_add, Real.mul_self_sqrt (by norm_num)]; ring
    have hle5 : Real.sqrt 2 * (2 + Real.sqrt 2) ≤ 5 := by rw [hmul]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hle5 hNpos.le]
  have hgrid_len : ∀ (a b c d : ℕ) (r : ℝ), 0 ≤ r →
      (((a : ℝ) / N - (c : ℝ) / N) ^ 2 + ((b : ℝ) / N - (d : ℝ) / N) ^ 2) = r ^ 2 →
      ‖gridPoint N a b - gridPoint N c d‖ = r := fun a b c d r hr hsq ↦
    (sq_eq_sq₀ (norm_nonneg _) hr).mp (by
      rw [norm_sq_eq_coord_sum]; simpa [gridPoint_zero, gridPoint_one] using hsq)
  have h1N : ∀ (a : ℕ), (((a : ℝ) + 1) / N - (a : ℝ) / N) ^ 2 = (1 / N : ℝ) ^ 2 := fun a ↦ by
    field_simp [hNne]; ring
  have h1N' : ∀ (a : ℕ), ((a : ℝ) / N - ((a : ℝ) + 1) / N) ^ 2 = (1 / N : ℝ) ^ 2 := fun a ↦ by
    rw [show ((a : ℝ) / N - ((a : ℝ) + 1) / N) ^ 2 =
      (((a : ℝ) + 1) / N - (a : ℝ) / N) ^ 2 by ring]; exact h1N a
  have hdiag : ∀ (a b : ℕ), (((a : ℝ) / N - ((a : ℝ) + 1) / N) ^ 2 +
      ((b : ℝ) / N - ((b : ℝ) + 1) / N) ^ 2) = (Real.sqrt 2 / N) ^ 2 := fun a b ↦ by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hNne]; ring
  rcases (mem_uniformTriMesh_iff hN).mp hT with ⟨i, j, rfl | rfl⟩
  · refine hcore (lowerTri N hN i j) (by rw [triangleDiam_def, diam_lowerTri_closedInterior])
      (by rw [triangleArea_def, hsgn_lower, abs_of_pos (by positivity)]) ?_
    have hl0 : triangleEdgeLength (lowerTri N hN i j) 0 = 1 / N := by
      rw [triangleEdgeLength_def]; exact hgrid_len _ _ _ _ _ (by positivity)
        (by simp [Nat.cast_add, Nat.cast_one, h1N j])
    have hl1 : triangleEdgeLength (lowerTri N hN i j) 1 = Real.sqrt 2 / N := by
      rw [triangleEdgeLength_def]; exact hgrid_len _ _ _ _ _ (by positivity)
        (by simpa [Nat.cast_add, Nat.cast_one] using hdiag i j)
    have hl2 : triangleEdgeLength (lowerTri N hN i j) 2 = 1 / N := by
      rw [triangleEdgeLength_def]; exact hgrid_len _ _ _ _ _ (by positivity)
        (by simp [Nat.cast_add, Nat.cast_one, h1N i])
    rw [trianglePerimeter_def, Fin.sum_univ_three, hl0, hl1, hl2]; ring
  · refine hcore (upperTri N hN i j) (by rw [triangleDiam_def, diam_upperTri_closedInterior])
      (by rw [triangleArea_def, hsgn_upper, abs_of_pos (by positivity)]) ?_
    have hu0 : triangleEdgeLength (upperTri N hN i j) 0 = 1 / N := by
      rw [triangleEdgeLength_def]; exact hgrid_len _ _ _ _ _ (by positivity)
        (by simp [Nat.cast_add, Nat.cast_one, h1N' i])
    have hu1 : triangleEdgeLength (upperTri N hN i j) 1 = 1 / N := by
      rw [triangleEdgeLength_def]; exact hgrid_len _ _ _ _ _ (by positivity)
        (by simp [Nat.cast_add, Nat.cast_one, h1N' j])
    have hu2 : triangleEdgeLength (upperTri N hN i j) 2 = Real.sqrt 2 / N := by
      rw [triangleEdgeLength_def]; refine hgrid_len _ _ _ _ _ (by positivity) ?_
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (((i : ℝ) + 1) / N - (i : ℝ) / N) ^ 2 + (((j : ℝ) + 1) / N - (j : ℝ) / N) ^ 2 =
        ((i : ℝ) / N - ((i : ℝ) + 1) / N) ^ 2 + ((j : ℝ) / N - ((j : ℝ) + 1) / N) ^ 2 by ring]
      exact hdiag i j
    rw [trianglePerimeter_def, Fin.sum_univ_three, hu0, hu1, hu2]; ring

/-- Positive shape-regularity witness on `refTriangle`: `IsShapeRegularTriangle 5 refTriangle`. -/
theorem isShapeRegularTriangle_refTriangle : IsShapeRegularTriangle 5 refTriangle := by
  refine ⟨by norm_num, ?_⟩
  have hperim : trianglePerimeter refTriangle = 2 + Real.sqrt 2 := by
    rw [trianglePerimeter_def, Fin.sum_univ_three]
    simp only [triangleEdgeLength_refTriangle]; dsimp; ring
  have hdiam : triangleDiam refTriangle = Real.sqrt 2 := by
    rw [triangleDiam_eq_sup_edgeLength]
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h0 : triangleEdgeLength refTriangle 0 = Real.sqrt 2 := triangleEdgeLength_refTriangle 0
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
      rw [triangleEdgeLength_refTriangle]; fin_cases i <;> [exact le_rfl; exact hs2; exact hs2])
      (h0 ▸ Finset.le_sup' (triangleEdgeLength refTriangle) (Finset.mem_univ 0))
  rw [hdiam, triangleInradius_def, triangleArea_refTriangle, hperim,
    show 5 * (2 * (1 / 2) / (2 + Real.sqrt 2)) = 5 / (2 + Real.sqrt 2) by ring,
    le_div_iff₀ (by positivity)]
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul : Real.sqrt 2 * (2 + Real.sqrt 2) = 2 * Real.sqrt 2 + 2 := by
    rw [mul_add, Real.mul_self_sqrt (by norm_num)]; ring
  linarith

/-- Negative shape-regularity separation witness: for every `σ > 0`, there exists a nondegenerate
planar triangle failing `IsShapeRegularTriangle σ T`. -/
theorem exists_not_isShapeRegularTriangle {σ : ℝ} (hσ : 0 < σ) :
    ∃ T : Affine.Triangle ℝ Vec2, ¬ IsShapeRegularTriangle σ T := by
  let ε : ℝ := 1 / (σ + 1)
  have hε : 0 < ε := by positivity
  let T : Affine.Triangle ℝ Vec2 :=
    { points := ![vec2 0 0, vec2 1 0, vec2 0 ε]
      independent := by
        rw [affineIndependent_iff_triangleSignedAreaPts_ne_zero, triangleSignedAreaPts_def]
        change (((1 - 0) * (ε - 0) - (0 - 0) * (0 - 0)) / 2) ≠ 0; linarith }
  refine ⟨T, fun hreg ↦ ?_⟩
  have harea : triangleArea T = ε / 2 := by
    rw [triangleArea_def, triangleSignedArea_def, triangleSignedAreaPts_def]
    change |((1 - 0) * (ε - 0) - (0 - 0) * (0 - 0)) / 2| = ε / 2
    rw [show ((1 - 0) * (ε - 0) - (0 - 0) * (0 - 0)) / 2 = ε / 2 by ring,
      abs_of_pos (by positivity)]
  have hdiam_ge : 1 ≤ triangleDiam T := by
    have h1 : triangleEdgeLength T 2 ≤ triangleDiam T := triangleEdgeLength_le_triangleDiam T 2
    have hl2 : triangleEdgeLength T 2 = 1 := by
      rw [triangleEdgeLength_def]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_eq_coord_sum]; simp [T]
    linarith
  have hrad_le : triangleInradius T ≤ ε / 2 := by
    rw [triangleInradius_def, harea, show 2 * (ε / 2) = ε by ring,
      div_le_iff₀ (trianglePerimeter_pos T)]
    exact (show ε ≤ (ε / 2) * 2 by linarith).trans (mul_le_mul_of_nonneg_left
      (by linarith [two_mul_triangleDiam_le_trianglePerimeter T]) (by positivity))
  have hbad : 1 ≤ σ * (ε / 2) :=
    hdiam_ge.trans (hreg.2.trans (mul_le_mul_of_nonneg_left hrad_le hreg.1.le))
  have hlt : σ * (ε / 2) < 1 := by
    have hdiv : σ * (ε / 2) = σ / (2 * (σ + 1)) := by
      dsimp only [ε]; rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    linarith [hdiv, (div_lt_one (by positivity)).mpr (by linarith : σ < 2 * (σ + 1))]
  linarith
end ShapeRegularity
end FiniteElement.SimplicialSobolev
end
