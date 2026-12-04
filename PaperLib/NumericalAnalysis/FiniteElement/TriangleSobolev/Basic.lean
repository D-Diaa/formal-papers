module

public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.Convex.Measure
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Reference Open Triangle, Affine Pullback Charts, Shape Regularity, and Sobolev Scaling

Develops planar reference triangle geometry, Lipschitz domain regularity, affine triangle charts,
shape-regularity and quasi-uniformity predicates, explicit $2 \times 2$ operator norm bounds,
and two-sided affine pullback scaling for `TauCeti.Wkp` Sobolev seminorms on triangles in
`Vec2 = EuclideanSpace ℝ (Fin 2)`.

## Main declarations
- Reference triangle: `PaperLib.FiniteElement.refTriOpen`,
  `PaperLib.FiniteElement.mem_refTriOpen_iff`, `PaperLib.FiniteElement.isOpen_refTriOpen`,
  `PaperLib.FiniteElement.convex_refTriOpen`, `PaperLib.FiniteElement.isBounded_refTriOpen`,
  `PaperLib.FiniteElement.interior_refTriangle2D_closedInterior`,
  `PaperLib.FiniteElement.closure_refTriOpen`, `PaperLib.FiniteElement.volume_refTriOpen`.
- Lipschitz regularity: `PaperLib.FiniteElement.vec2LinearIsometryEquivProdL2`,
  `PaperLib.FiniteElement.vec2AffineEquivProdL2`,
  `PaperLib.FiniteElement.isLipschitzDomain_refTriOpen`,
  `PaperLib.FiniteElement.exists_isLipschitzDomainWith_refTriOpen`.
- Affine chart & topology: `PaperLib.FiniteElement.triangleLinearEquiv`,
  `PaperLib.FiniteElement.triangleAffineEquiv`, `PaperLib.FiniteElement.det_triangleLinearEquiv`,
  `PaperLib.FiniteElement.triangleAffineEquiv_refTriangle2D_points`,
  `PaperLib.FiniteElement.image_triangleAffineEquiv_closedInterior`,
  `PaperLib.FiniteElement.image_triangleAffineEquiv_refTriOpen`,
  `PaperLib.FiniteElement.isOpen_interior_closedInterior`,
  `PaperLib.FiniteElement.volume_frontier_triangle_eq_zero`,
  `PaperLib.FiniteElement.triInteriorOpen`.
- Diameter, area, shape regularity & operator norms:
  `PaperLib.FiniteElement.diam_closedInterior_eq_max_edge`,
  `PaperLib.FiniteElement.TriangleSobolev.diam_closedInterior_pos`,
  `PaperLib.FiniteElement.volume_real_interior_eq_triArea`,
  `PaperLib.FiniteElement.abs_det_triangleLinearEquiv`,
  `PaperLib.FiniteElement.TriangleSobolev.volume_real_closedInterior_pos`,
  `PaperLib.FiniteElement.IsShapeRegularTriangle`,
  `PaperLib.FiniteElement.IsQuasiUniformTriangulation`,
  `PaperLib.FiniteElement.norm_triangleLinearEquiv_le`,
  `PaperLib.FiniteElement.norm_triangleLinearEquiv_symm_le`,
  `PaperLib.FiniteElement.norm_triangleLinearEquiv_symm_le_of_isShapeRegular`.
- Sobolev pullback scaling: `PaperLib.FiniteElement.exists_pullback_triangle_Wkp`,
  `PaperLib.FiniteElement.exists_pullback_triangle_Wkp_of_isShapeRegular`.
- Witnesses: `PaperLib.FiniteElement.diam_refTriangle2D_closedInterior`,
  `PaperLib.FiniteElement.volume_real_refTriangle2D_closedInterior`,
  `PaperLib.FiniteElement.isShapeRegularTriangle_refTriangle2D`,
  `PaperLib.FiniteElement.isQuasiUniformTriangulation_refTriangle2D`,
  `PaperLib.FiniteElement.needleTriangle2D`,
  `PaperLib.FiniteElement.not_isShapeRegularTriangle_needleTriangle2D`,
  `PaperLib.FiniteElement.exists_not_isShapeRegularTriangle`,
  `PaperLib.FiniteElement.exists_not_isQuasiUniformTriangulation`.

## References
- S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2007, DOI: 10.1007/978-0-387-75934-0.
- J. H. Bramble and S. R. Hilbert, *Estimation of Linear Functionals on Sobolev Spaces with
  Application to Fourier Transforms and Spline Interpolation*, SIAM J. Numer. Anal. 7 (1970),
  DOI: 10.1137/0707006.
- L. Mu, X. Wang, and Y. Wang, *Shape regularity conditions for polygonal/polyhedral meshes,
  exemplified in a discontinuous Galerkin discretization*, Numer. Methods Partial Differential
  Equations (2014), DOI: 10.1002/num.21905.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, MR1157815.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff InnerProductSpace

open FiniteElement PaperLib.FiniteElement.TaylorHood

namespace PaperLib.FiniteElement

/-! ### 1. Reference Open Triangle and Closed-Interior Identification -/

section ReferenceTriangle

/-- Reference open right triangle `{x : Vec2 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}`. -/
def refTriOpen : Opens Vec2 where
  carrier := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
  is_open' := by
    have c0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
    have c1 : Continuous (fun x : Vec2 ↦ x 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
    have hEq : {x : Vec2 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} =
        {x : Vec2 | 0 < x 0} ∩ ({x : Vec2 | 0 < x 1} ∩ {x : Vec2 | x 0 + x 1 < 1}) := by
      ext x; simp
    rw [hEq]
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt (c0.add c1) continuous_const))

/-- Definitional carrier formula for `refTriOpen`. -/
theorem refTriOpen_def :
    (refTriOpen : Set Vec2) = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} := by rfl

/-- Coordinate-inequality membership characterization of `refTriOpen`. -/
@[grind =]
theorem mem_refTriOpen_iff {x : Vec2} :
    x ∈ refTriOpen ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by rfl

/-- `refTriOpen` is open in `Vec2`. -/
theorem isOpen_refTriOpen : IsOpen (refTriOpen : Set Vec2) := refTriOpen.isOpen

/-- `refTriOpen` is convex in `Vec2`. -/
theorem convex_refTriOpen : Convex ℝ (refTriOpen : Set Vec2) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_refTriOpen_iff, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp [hy.1]
    · nlinarith [hx.1, hy.1]
  · rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp [hy.2.1]
    · nlinarith [hx.2.1, hy.2.1]
  · have hsum : a * x 0 + b * y 0 + (a * x 1 + b * y 1) =
        a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
    rw [hsum]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp [hy.2.2]
    · nlinarith [hx.2.2, hy.2.2]

/-- `refTriOpen` is bounded in `Vec2` (contained in the closed ball of radius `2` around `0`). -/
theorem isBounded_refTriOpen : Bornology.IsBounded (refTriOpen : Set Vec2) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := hx
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_eq_coord_sum]
    nlinarith [hx'.1, hx'.2.1, hx'.2.2]
  nlinarith [norm_nonneg x]

/-- `refTriOpen` is nonempty (contains `(1/3, 1/3)`). -/
theorem nonempty_refTriOpen : (refTriOpen : Set Vec2).Nonempty := by
  refine ⟨vec2 (1 / 3) (1 / 3), ?_⟩
  simp only [SetLike.mem_coe, mem_refTriOpen_iff, vec2_zero, vec2_one]
  norm_num

/-- Vertex-tuple identification `refTriangle2D.points = ![vec2 0 0, vec2 1 0, vec2 0 1]`. -/
theorem refTriangle2D_points_eq :
    refTriangle2D.points = ![vec2 0 0, vec2 1 0, vec2 0 1] := rfl

/-- Coordinate-inequality characterization of `refTriangle2D.closedInterior`. -/
theorem mem_refTriangle2D_closedInterior_iff {x : Vec2} :
    x ∈ refTriangle2D.closedInterior ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    rw [← refTriangle2D.convexHull_eq_closedInterior,
      convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hx
    let w' : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nn : ∀ i : Fin 3, 0 ≤ w' i := fun i ↦ by
      by_cases his : i ∈ s
      · simp [w', his, hw_nn i his]
      · simp [w', his]
    have hw'_sum : ∑ i : Fin 3, w' i = 1 := by
      rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    have hcomb' : Finset.univ.affineCombination ℝ refTriangle2D.points w' = x := by
      rw [← hcomb,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum 0,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
        Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, w', ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum, Fin.sum_univ_three] at hcomb'
    have hx0 := congrArg (fun u : Vec2 ↦ u 0) hcomb'
    have hx1 := congrArg (fun u : Vec2 ↦ u 1) hcomb'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refTriangle2D_points_zero,
      refTriangle2D_points_one, refTriangle2D_points_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at hx0 hx1
    rw [Fin.sum_univ_three] at hw'_sum
    have h0 := hw'_nn 0
    have h1 := hw'_nn 1
    have h2 := hw'_nn 2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hsum⟩
    let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> linarith
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp [w]; ring
    have hcomb : Finset.univ.affineCombination ℝ refTriangle2D.points w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext j; fin_cases j <;> simp [w]
    rw [← refTriangle2D.convexHull_eq_closedInterior,
      convexHull_range_eq_exists_affineCombination]
    exact ⟨Finset.univ, w, hw_nn, hw_sum, hcomb⟩

/-- The topological interior of `refTriangle2D.closedInterior` is `refTriOpen`. -/
theorem interior_refTriangle2D_closedInterior :
    interior refTriangle2D.closedInterior = (refTriOpen : Set Vec2) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : ∀ δ : Vec2, ‖δ‖ < r → x + δ ∈ refTriangle2D.closedInterior := fun δ hδ ↦
      interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm]))
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → ‖vec2 a b‖ < r := fun a b h ↦ by
      have hsq : ‖vec2 a b‖ ^ 2 < r ^ 2 := by rwa [norm_vec2_sq]
      nlinarith [norm_nonneg (vec2 a b)]
    have hm0 := (mem_refTriangle2D_closedInterior_iff).mp
      (hmem _ (hnorm (-(r / 2)) 0 (by nlinarith)))
    have hm1 := (mem_refTriangle2D_closedInterior_iff).mp
      (hmem _ (hnorm 0 (-(r / 2)) (by nlinarith)))
    have hp0 := (mem_refTriangle2D_closedInterior_iff).mp
      (hmem _ (hnorm (r / 2) 0 (by nlinarith)))
    simp only [PiLp.add_apply, vec2_zero, vec2_one, add_zero] at hm0 hm1 hp0
    simp only [SetLike.mem_coe, mem_refTriOpen_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine interior_maximal (fun x hx ↦ ?_) isOpen_refTriOpen
    exact mem_refTriangle2D_closedInterior_iff.mpr ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- The closure of `refTriOpen` equals `refTriangle2D.closedInterior`. -/
theorem closure_refTriOpen :
    closure (refTriOpen : Set Vec2) = refTriangle2D.closedInterior := by
  have hconv : Convex ℝ refTriangle2D.closedInterior := by
    rw [← refTriangle2D.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ (Set.range refTriangle2D.points)
  have hne : (interior refTriangle2D.closedInterior).Nonempty := by
    rw [interior_refTriangle2D_closedInterior]
    exact nonempty_refTriOpen
  rw [← interior_refTriangle2D_closedInterior,
    hconv.closure_interior_eq_closure_of_nonempty_interior hne,
    refTriangle2D.isClosed_closedInterior.closure_eq]

/-- Lebesgue measure of the open reference triangle `refTriOpen` equals `1 / 2`. -/
theorem volume_refTriOpen :
    volume (refTriOpen : Set Vec2) = ENNReal.ofReal (1 / 2) := by
  have hfr : volume (frontier refTriangle2D.closedInterior) = 0 := by
    rw [← refTriangle2D.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range refTriangle2D.points)).addHaar_frontier volume
  have hmeas_eq : volume (refTriOpen : Set Vec2) = volume refTriangle2D.closedInterior := by
    rw [← interior_refTriangle2D_closedInterior]
    exact measure_interior_of_null_frontier hfr
  have hreal : volume.real refTriangle2D.closedInterior = 1 / 2 := by
    rw [← SimplexSpline.triArea_eq_volume_real refTriangle2D, SimplexSpline.triArea_def,
      SimplexSpline.signedArea_def]
    simp only [refTriangle2D_points_zero, refTriangle2D_points_one, refTriangle2D_points_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hmeas_eq, ← hreal, Measure.real,
    ENNReal.ofReal_toReal refTriangle2D.isCompact_closedInterior.measure_lt_top.ne]

end ReferenceTriangle

/-! ### 2. Lipschitz Domain Regularity of `refTriOpen` -/

section LipschitzRegularity

/-- Linear isometric equivalence identifying `Vec2 = EuclideanSpace ℝ (Fin 2)` with
`WithLp 2 (ℝ × ℝ)`. -/
def vec2LinearIsometryEquivProdL2 : Vec2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearIsometryEquiv.mk
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ vec2 p.fst p.snd
      left_inv := fun x ↦ vec2_eta x
      right_inv := fun _ ↦ rfl }
    fun x ↦ by
      rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rfl

/-- Coordinate evaluation of `vec2LinearIsometryEquivProdL2`. -/
@[simp, grind =]
theorem vec2LinearIsometryEquivProdL2_apply (x : Vec2) :
    vec2LinearIsometryEquivProdL2 x = WithLp.toLp 2 (x 0, x 1) := by rfl

/-- Inverse evaluation of `vec2LinearIsometryEquivProdL2`. -/
@[simp, grind =]
theorem vec2LinearIsometryEquivProdL2_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    vec2LinearIsometryEquivProdL2.symm p = vec2 p.fst p.snd := by rfl

/-- Affine isometric equivalence `Vec2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)` for Lipschitz domain transport. -/
def vec2AffineEquivProdL2 : Vec2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
  vec2LinearIsometryEquivProdL2.toAffineIsometryEquiv

/-- Definitional formula for `vec2AffineEquivProdL2`. -/
theorem vec2AffineEquivProdL2_def :
    vec2AffineEquivProdL2 = vec2LinearIsometryEquivProdL2.toAffineIsometryEquiv := by rfl

/-- Forward evaluation of `vec2AffineEquivProdL2`. -/
@[simp, grind =]
theorem vec2AffineEquivProdL2_apply (x : Vec2) :
    vec2AffineEquivProdL2 x = WithLp.toLp 2 (x 0, x 1) := by rfl

/-- Inverse evaluation of `vec2AffineEquivProdL2`. -/
@[simp, grind =]
theorem vec2AffineEquivProdL2_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    vec2AffineEquivProdL2.symm p = vec2 p.fst p.snd := by rfl

/-- The open reference triangle `refTriOpen` is a Lipschitz domain modeled on `ℝ × ℝ`. -/
theorem isLipschitzDomain_refTriOpen : (refTriOpen : Set Vec2).IsLipschitzDomain ℝ :=
  convex_refTriOpen.isLipschitzDomain_of_affineIsometryEquiv isOpen_refTriOpen
    vec2AffineEquivProdL2

/-- The open reference triangle `refTriOpen` (transported to `WithLp 2 (ℝ × ℝ)`) is a uniform
`L`-Lipschitz domain for some `L ≥ 0`. -/
theorem exists_isLipschitzDomainWith_refTriOpen :
    ∃ L : ℝ≥0, (vec2AffineEquivProdL2 '' (refTriOpen : Set Vec2)).IsLipschitzDomainWith L :=
  convex_refTriOpen.exists_isLipschitzDomainWith_image_of_isBounded
    isOpen_refTriOpen isBounded_refTriOpen vec2AffineEquivProdL2

end LipschitzRegularity

/-! ### 3. Affine Triangle Chart and Interior Characterization -/

section TriangleChart

private def triDet (T : Affine.Triangle ℝ Vec2) : ℝ :=
  (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
    (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1)

private lemma triDet_ne_zero (T : Affine.Triangle ℝ Vec2) : triDet T ≠ 0 := by
  intro hdet
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  have hlin := Fintype.linearIndependent_iff.mp hind
  let v₁ : Vec2 := T.points 1 - T.points 0
  let v₂ : Vec2 := T.points 2 - T.points 0
  let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hne : i1 ≠ i2 := by decide
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
  have hlin_pair : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hsum : ∑ i : {x : Fin 3 // x ≠ 0},
        (if i = i1 then a else b) • (T.points i -ᵥ T.points 0) = 0 := by
      rw [huniv, Finset.sum_pair hne]; simpa [i1, i2, v₁, v₂, vsub_eq_sub] using hab
    exact ⟨by simpa [i1] using hlin _ hsum i1, by simpa [hne.symm] using hlin _ hsum i2⟩
  have hv1_0 : v₁ 0 = T.points 1 0 - T.points 0 0 := rfl
  have hv1_1 : v₁ 1 = T.points 1 1 - T.points 0 1 := rfl
  have hv2_0 : v₂ 0 = T.points 2 0 - T.points 0 0 := rfl
  have hv2_1 : v₂ 1 = T.points 2 1 - T.points 0 1 := rfl
  have h1 := hlin_pair (v₂ 1) (-v₁ 1) (by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      dsimp [triDet] at hdet; rw [hv1_0, hv1_1, hv2_0, hv2_1]; linarith
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring)
  have h2 := hlin_pair (-v₂ 0) (v₁ 0) (by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      dsimp [triDet] at hdet; rw [hv1_0, hv1_1, hv2_0, hv2_1]; linarith)
  have h3 := hlin_pair 1 0 (by
    ext j; fin_cases j <;> simp [neg_eq_zero.mp h1.2, h2.2])
  exact one_ne_zero h3.1

/-- Continuous linear equivalence sending `(1, 0)` to `T.points 1 - T.points 0` and `(0, 1)` to
`T.points 2 - T.points 0`. -/
def triangleLinearEquiv (T : Affine.Triangle ℝ Vec2) : Vec2 ≃L[ℝ] Vec2 :=
  let v₁ : Vec2 := T.points 1 - T.points 0
  let v₂ : Vec2 := T.points 2 - T.points 0
  let D : ℝ := triDet T
  have hv1_0 : v₁ 0 = T.points 1 0 - T.points 0 0 := rfl
  have hv1_1 : v₁ 1 = T.points 1 1 - T.points 0 1 := rfl
  have hv2_0 : v₂ 0 = T.points 2 0 - T.points 0 0 := rfl
  have hv2_1 : v₂ 1 = T.points 2 1 - T.points 0 1 := rfl
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ x 0 • v₁ + x 1 • v₂
      invFun := fun y ↦
        vec2 ((v₂ 1 * y 0 - v₂ 0 * y 1) / D) ((-v₁ 1 * y 0 + v₁ 0 * y 1) / D)
      map_add' := fun _ _ ↦ by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by
        have hD := triDet_ne_zero T
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hnum : v₂ 1 * (x 0 * v₁ 0 + x 1 * v₂ 0) -
              v₂ 0 * (x 0 * v₁ 1 + x 1 * v₂ 1) = x 0 * D := by
            dsimp [D, triDet]; rw [hv1_0, hv1_1, hv2_0, hv2_1]; ring
          change (v₂ 1 * (x 0 * v₁ 0 + x 1 * v₂ 0) -
              v₂ 0 * (x 0 * v₁ 1 + x 1 * v₂ 1)) / D = x 0
          rw [hnum, mul_div_cancel_right₀ _ hD]
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hnum : -v₁ 1 * (x 0 * v₁ 0 + x 1 * v₂ 0) +
              v₁ 0 * (x 0 * v₁ 1 + x 1 * v₂ 1) = x 1 * D := by
            dsimp [D, triDet]; rw [hv1_0, hv1_1, hv2_0, hv2_1]; ring
          change (-v₁ 1 * (x 0 * v₁ 0 + x 1 * v₂ 0) +
              v₁ 0 * (x 0 * v₁ 1 + x 1 * v₂ 1)) / D = x 1
          rw [hnum, mul_div_cancel_right₀ _ hD]
      right_inv := fun y ↦ by
        have hD := triDet_ne_zero T
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_zero, vec2_one]
          have hnum : (v₂ 1 * y 0 - v₂ 0 * y 1) * v₁ 0 +
              (-v₁ 1 * y 0 + v₁ 0 * y 1) * v₂ 0 = y 0 * D := by
            dsimp [D, triDet]; rw [hv1_0, hv1_1, hv2_0, hv2_1]; ring
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum,
            mul_div_cancel_right₀ _ hD]
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_zero, vec2_one]
          have hnum : (v₂ 1 * y 0 - v₂ 0 * y 1) * v₁ 1 +
              (-v₁ 1 * y 0 + v₁ 0 * y 1) * v₂ 1 = y 1 * D := by
            dsimp [D, triDet]; rw [hv1_0, hv1_1, hv2_0, hv2_1]; ring
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum,
            mul_div_cancel_right₀ _ hD] }

/-- Linear-combination formula for `triangleLinearEquiv T x`. -/
theorem triangleLinearEquiv_apply_eq (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleLinearEquiv T x =
      x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0) := by rfl

/-- Coordinate evaluation of `triangleLinearEquiv T`. -/
@[simp, grind =]
theorem triangleLinearEquiv_apply (T : Affine.Triangle ℝ Vec2) (x : Vec2) (i : Fin 2) :
    triangleLinearEquiv T x i =
      x 0 * (T.points 1 i - T.points 0 i) + x 1 * (T.points 2 i - T.points 0 i) := by rfl

private theorem det_triangleLinearEquiv_eq (T : Affine.Triangle ℝ Vec2) :
    LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2) = triDet T := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, e]
  rfl

/-- Explicit `2 × 2` determinant formula for `triangleLinearEquiv T`. -/
theorem det_triangleLinearEquiv (T : Affine.Triangle ℝ Vec2) :
    LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2) =
      (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1) :=
  det_triangleLinearEquiv_eq T

/-- Inverse coordinate evaluation of `triangleLinearEquiv T`. -/
theorem triangleLinearEquiv_symm_apply_eq (T : Affine.Triangle ℝ Vec2) (y : Vec2) :
    (triangleLinearEquiv T).symm y =
      vec2
        (((T.points 2 1 - T.points 0 1) * y 0 - (T.points 2 0 - T.points 0 0) * y 1) /
          LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2))
        ((-(T.points 1 1 - T.points 0 1) * y 0 + (T.points 1 0 - T.points 0 0) * y 1) /
          LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2)) := by
  rw [det_triangleLinearEquiv_eq]; rfl

/-- Action of `triangleLinearEquiv T` on `(1, 0)`. -/
@[simp]
theorem triangleLinearEquiv_vec2_one_zero (T : Affine.Triangle ℝ Vec2) :
    triangleLinearEquiv T (vec2 1 0) = T.points 1 - T.points 0 := by
  ext i; simp

/-- Action of `triangleLinearEquiv T` on `(0, 1)`. -/
@[simp]
theorem triangleLinearEquiv_vec2_zero_one (T : Affine.Triangle ℝ Vec2) :
    triangleLinearEquiv T (vec2 0 1) = T.points 2 - T.points 0 := by
  ext i; simp

/-- Affine chart equivalence `Vec2 ≃ᵃ[ℝ] Vec2` sending `refTriangle2D` onto `T`. -/
def triangleAffineEquiv (T : Affine.Triangle ℝ Vec2) : Vec2 ≃ᵃ[ℝ] Vec2 :=
  (triangleLinearEquiv T).toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Vec2 (T.points 0))

/-- Definitional formula for `triangleAffineEquiv`. -/
theorem triangleAffineEquiv_def (T : Affine.Triangle ℝ Vec2) :
    triangleAffineEquiv T =
      (triangleLinearEquiv T).toLinearEquiv.toAffineEquiv.trans
        (AffineEquiv.constVAdd ℝ Vec2 (T.points 0)) := by rfl

/-- Forward evaluation `triangleAffineEquiv T x = T.points 0 + triangleLinearEquiv T x`. -/
@[simp, grind =]
theorem triangleAffineEquiv_apply (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleAffineEquiv T x = T.points 0 + triangleLinearEquiv T x := by rfl

/-- Inverse evaluation
`(triangleAffineEquiv T).symm y = (triangleLinearEquiv T).symm (y - T.points 0)`. -/
@[simp, grind =]
theorem triangleAffineEquiv_symm_apply (T : Affine.Triangle ℝ Vec2) (y : Vec2) :
    (triangleAffineEquiv T).symm y = (triangleLinearEquiv T).symm (y - T.points 0) := by
  rw [AffineEquiv.symm_apply_eq, triangleAffineEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  abel

/-- Continuity of `triangleAffineEquiv T`. -/
theorem continuous_triangleAffineEquiv (T : Affine.Triangle ℝ Vec2) :
    Continuous (triangleAffineEquiv T) := by
  have h : (triangleAffineEquiv T : Vec2 → Vec2) =
      fun x ↦ T.points 0 + triangleLinearEquiv T x := funext (triangleAffineEquiv_apply T)
  rw [h]
  exact continuous_const.add (triangleLinearEquiv T).continuous

/-- Continuity of `(triangleAffineEquiv T).symm`. -/
theorem continuous_triangleAffineEquiv_symm (T : Affine.Triangle ℝ Vec2) :
    Continuous ((triangleAffineEquiv T).symm) := by
  have h : ((triangleAffineEquiv T).symm : Vec2 → Vec2) =
      fun y ↦ (triangleLinearEquiv T).symm (y - T.points 0) :=
    funext (triangleAffineEquiv_symm_apply T)
  rw [h]
  exact (triangleLinearEquiv T).symm.continuous.comp (continuous_id.sub continuous_const)

private def triangleHomeomorph (T : Affine.Triangle ℝ Vec2) : Vec2 ≃ₜ Vec2 where
  toEquiv := (triangleAffineEquiv T).toEquiv
  continuous_toFun := continuous_triangleAffineEquiv T
  continuous_invFun := continuous_triangleAffineEquiv_symm T

/-- `triangleAffineEquiv T` maps the vertices of `refTriangle2D` to the vertices of `T`. -/
theorem triangleAffineEquiv_refTriangle2D_points (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleAffineEquiv T (refTriangle2D.points i) = T.points i := by
  fin_cases i
  · change T.points 0 + triangleLinearEquiv T (vec2 0 0) = T.points 0
    simp
  · change T.points 0 + triangleLinearEquiv T (vec2 1 0) = T.points 1
    rw [triangleLinearEquiv_vec2_one_zero]; abel
  · change T.points 0 + triangleLinearEquiv T (vec2 0 1) = T.points 2
    rw [triangleLinearEquiv_vec2_zero_one]; abel

/-- Image of `refTriangle2D.closedInterior` under `triangleAffineEquiv T` is `T.closedInterior`. -/
theorem image_triangleAffineEquiv_closedInterior (T : Affine.Triangle ℝ Vec2) :
    triangleAffineEquiv T '' refTriangle2D.closedInterior = T.closedInterior := by
  rw [← refTriangle2D.convexHull_eq_closedInterior, ← T.convexHull_eq_closedInterior,
    show (triangleAffineEquiv T : Vec2 → Vec2) = (triangleAffineEquiv T).toAffineMap from rfl,
    AffineMap.image_convexHull]
  congr 1
  ext y
  simp only [AffineEquiv.coe_toAffineMap, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (triangleAffineEquiv_refTriangle2D_points T i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨refTriangle2D.points i, ⟨i, rfl⟩, triangleAffineEquiv_refTriangle2D_points T i⟩

/-- Image of `refTriOpen` under `triangleAffineEquiv T` equals `interior T.closedInterior`. -/
theorem image_triangleAffineEquiv_refTriOpen (T : Affine.Triangle ℝ Vec2) :
    triangleAffineEquiv T '' (refTriOpen : Set Vec2) = interior T.closedInterior := by
  rw [← interior_refTriangle2D_closedInterior]
  change triangleHomeomorph T '' interior refTriangle2D.closedInterior = _
  rw [(triangleHomeomorph T).image_interior]
  exact congrArg interior (image_triangleAffineEquiv_closedInterior T)

/-- Preimage of `interior T.closedInterior` under `triangleAffineEquiv T` is `refTriOpen`. -/
theorem preimage_triangleAffineEquiv_interior (T : Affine.Triangle ℝ Vec2) :
    triangleAffineEquiv T ⁻¹' interior T.closedInterior = (refTriOpen : Set Vec2) := by
  rw [← image_triangleAffineEquiv_refTriOpen T,
    (triangleAffineEquiv T).injective.preimage_image]

/-- Topological interior `interior T.closedInterior` of a triangle is open. -/
theorem isOpen_interior_closedInterior (T : Affine.Triangle ℝ Vec2) :
    IsOpen (interior T.closedInterior) := isOpen_interior

/-- Closure of `interior T.closedInterior` recovers `T.closedInterior`. -/
private theorem closure_interior_closedInterior (T : Affine.Triangle ℝ Vec2) :
    closure (interior T.closedInterior) = T.closedInterior := by
  have hconv : Convex ℝ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ (Set.range T.points)
  have hne : (interior T.closedInterior).Nonempty := by
    rw [← image_triangleAffineEquiv_refTriOpen T]
    exact nonempty_refTriOpen.image _
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne,
    T.isClosed_closedInterior.closure_eq]

/-- Topological frontier of any planar triangle has Lebesgue measure zero. -/
theorem volume_frontier_triangle_eq_zero (T : Affine.Triangle ℝ Vec2) :
    volume (frontier T.closedInterior) = 0 := by
  rw [← T.convexHull_eq_closedInterior]
  exact (convex_convexHull ℝ (Set.range T.points)).addHaar_frontier volume

/-- Open interior of a planar affine triangle `T` as a `TopologicalSpace.Opens Vec2`. -/
def triInteriorOpen (T : Affine.Triangle ℝ Vec2) : Opens Vec2 :=
  ⟨interior T.closedInterior, isOpen_interior⟩

/-- Carrier of `triInteriorOpen T` is `interior T.closedInterior`. -/
@[simp, grind =]
theorem coe_triInteriorOpen (T : Affine.Triangle ℝ Vec2) :
    (triInteriorOpen T : Set Vec2) = interior T.closedInterior := by rfl

/-- Membership characterization for `triInteriorOpen T`. -/
theorem mem_triInteriorOpen_iff {T : Affine.Triangle ℝ Vec2} {x : Vec2} :
    x ∈ triInteriorOpen T ↔ x ∈ interior T.closedInterior := by rfl

end TriangleChart

/-! ### 4. Diameter, Area, Shape Regularity, and `2 × 2` Operator Norm Bounds -/

section ShapeRegularity

/-- Diameter of `T.closedInterior` equals the longest side length of `T`. -/
theorem diam_closedInterior_eq_max_edge (T : Affine.Triangle ℝ Vec2) :
    Metric.diam T.closedInterior =
      max (dist (T.points 0) (T.points 1))
        (max (dist (T.points 1) (T.points 2)) (dist (T.points 0) (T.points 2))) := by
  set M := max (dist (T.points 0) (T.points 1))
    (max (dist (T.points 1) (T.points 2)) (dist (T.points 0) (T.points 2)))
  have hM_nn : 0 ≤ M := dist_nonneg.trans (le_max_left _ _)
  have hbdd : Bornology.IsBounded T.closedInterior := T.isCompact_closedInterior.isBounded
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hM_nn fun x hx y hy ↦ ?_
    have hv : ∀ i : Fin 3, T.closedInterior ⊆ Metric.closedBall (T.points i) M := fun i ↦ by
      rw [← T.convexHull_eq_closedInterior]
      refine convexHull_min (fun z hz ↦ ?_) (convex_closedBall (T.points i) M)
      obtain ⟨j, rfl⟩ := hz
      rw [Metric.mem_closedBall, dist_comm]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first
        | (rw [dist_self]; exact hM_nn)
        | exact le_max_left _ _
        | exact (le_max_left _ _).trans (le_max_right _ _)
        | exact (le_max_right _ _).trans (le_max_right _ _)
        | (rw [dist_comm]; exact le_max_left _ _)
        | (rw [dist_comm]; exact (le_max_left _ _).trans (le_max_right _ _))
        | (rw [dist_comm]; exact (le_max_right _ _).trans (le_max_right _ _))
    have hxy : T.closedInterior ⊆ Metric.closedBall x M := by
      rw [← T.convexHull_eq_closedInterior]
      refine convexHull_min (fun z hz ↦ ?_) (convex_closedBall x M)
      obtain ⟨i, rfl⟩ := hz
      rw [Metric.mem_closedBall, dist_comm]
      exact Metric.mem_closedBall.mp (hv i hx)
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hxy hy)
  · refine max_le
      (Metric.dist_le_diam_of_mem hbdd (T.point_mem_closedInterior 0)
        (T.point_mem_closedInterior 1))
      (max_le
        (Metric.dist_le_diam_of_mem hbdd (T.point_mem_closedInterior 1)
          (T.point_mem_closedInterior 2))
        (Metric.dist_le_diam_of_mem hbdd (T.point_mem_closedInterior 0)
          (T.point_mem_closedInterior 2)))

/-- Every nondegenerate triangle `T` has strictly positive diameter. -/
theorem TriangleSobolev.diam_closedInterior_pos (T : Affine.Triangle ℝ Vec2) :
    0 < Metric.diam T.closedInterior := by
  rw [diam_closedInterior_eq_max_edge]
  have hne : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  exact lt_of_lt_of_le (dist_pos.mpr hne) (le_max_left _ _)

/-- Lebesgue area of `interior T.closedInterior` equals `volume.real T.closedInterior`. -/
theorem volume_real_interior_eq_triArea (T : Affine.Triangle ℝ Vec2) :
    volume.real (interior T.closedInterior) = volume.real T.closedInterior := by
  rw [Measure.real, measure_interior_of_null_frontier (volume_frontier_triangle_eq_zero T),
    ← Measure.real]

/-- `|det (triangleLinearEquiv T)|` equals twice the Lebesgue area of `T.closedInterior`. -/
theorem abs_det_triangleLinearEquiv (T : Affine.Triangle ℝ Vec2) :
    |LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2)| =
      2 * volume.real T.closedInterior := by
  rw [det_triangleLinearEquiv_eq, ← SimplexSpline.triArea_eq_volume_real T,
    SimplexSpline.triArea_def, SimplexSpline.signedArea_def]
  have h : triDet T =
      2 * (((T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)) / 2) := by
    dsimp [triDet]; ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Every nondegenerate triangle `T` has strictly positive Lebesgue area. -/
theorem TriangleSobolev.volume_real_closedInterior_pos (T : Affine.Triangle ℝ Vec2) :
    0 < volume.real T.closedInterior := by
  have hpos : 0 < |LinearMap.det (triangleLinearEquiv T : Vec2 →ₗ[ℝ] Vec2)| := by
    rw [det_triangleLinearEquiv_eq T]
    exact abs_pos.mpr (triDet_ne_zero T)
  rw [abs_det_triangleLinearEquiv T] at hpos
  linarith

/-- Shape-regularity predicate: `0 < σ` and `diam(T)^2 ≤ σ · |T|`. -/
def IsShapeRegularTriangle (σ : ℝ) (T : Affine.Triangle ℝ Vec2) : Prop :=
  0 < σ ∧ (Metric.diam T.closedInterior) ^ 2 ≤ σ * volume.real T.closedInterior

/-- Definitional unfolding of `IsShapeRegularTriangle`. -/
theorem isShapeRegularTriangle_def (σ : ℝ) (T : Affine.Triangle ℝ Vec2) :
    IsShapeRegularTriangle σ T =
      (0 < σ ∧ (Metric.diam T.closedInterior) ^ 2 ≤ σ * volume.real T.closedInterior) := by rfl

/-- Characterization of `IsShapeRegularTriangle`. -/
@[simp, grind =]
theorem isShapeRegularTriangle_iff {σ : ℝ} {T : Affine.Triangle ℝ Vec2} :
    IsShapeRegularTriangle σ T ↔
      0 < σ ∧ (Metric.diam T.closedInterior) ^ 2 ≤ σ * volume.real T.closedInterior := by rfl

/-- Monotonicity of `IsShapeRegularTriangle` in the constant `σ`. -/
theorem IsShapeRegularTriangle.mono {σ₁ σ₂ : ℝ} {T : Affine.Triangle ℝ Vec2}
    (h : IsShapeRegularTriangle σ₁ T) (hσ : σ₁ ≤ σ₂) : IsShapeRegularTriangle σ₂ T :=
  ⟨h.1.trans_le hσ, h.2.trans (mul_le_mul_of_nonneg_right hσ (measureReal_nonneg))⟩

/-- Quasi-uniformity of a nonempty finite triangle mesh with parameters `(σ, τ)`: every triangle is
`σ`-shape-regular and `meshWidth ≤ τ * Metric.diam T.closedInterior` for every `T ∈ mesh`. -/
def IsQuasiUniformTriangulation (σ τ : ℝ) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Prop :=
  ∃ hne : mesh.Nonempty, 0 < τ ∧ (∀ T ∈ mesh, IsShapeRegularTriangle σ T) ∧
    ∀ T ∈ mesh,
      mesh.sup' hne (fun T' ↦ Metric.diam T'.closedInterior) ≤ τ * Metric.diam T.closedInterior

/-- Equivalent pairwise-diameter characterization of `IsQuasiUniformTriangulation`. -/
@[grind =]
theorem isQuasiUniformTriangulation_iff {σ τ : ℝ} {mesh : Finset (Affine.Triangle ℝ Vec2)} :
    IsQuasiUniformTriangulation σ τ mesh ↔
      mesh.Nonempty ∧ 0 < τ ∧ (∀ T ∈ mesh, IsShapeRegularTriangle σ T) ∧
        ∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh,
          Metric.diam T₁.closedInterior ≤ τ * Metric.diam T₂.closedInterior := by
  constructor
  · rintro ⟨hne, hτ, hreg, hdiam⟩
    refine ⟨hne, hτ, hreg, fun T₁ h₁ T₂ h₂ ↦ ?_⟩
    exact (Finset.le_sup' (fun T' : Affine.Triangle ℝ Vec2 ↦ Metric.diam T'.closedInterior)
      h₁).trans (hdiam T₂ h₂)
  · rintro ⟨hne, hτ, hreg, hdiam⟩
    exact ⟨hne, hτ, hreg, fun T₂ h₂ ↦ Finset.sup'_le hne _ fun T₁ h₁ ↦ hdiam T₁ h₁ T₂ h₂⟩

/-- Bridge expressing `IsQuasiUniformTriangulation` directly in terms of `TaylorHood.meshWidth`. -/
theorem isQuasiUniformTriangulation_iff_meshWidth [DecidableEq (Set Vec2)] {σ τ : ℝ}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} :
    IsQuasiUniformTriangulation σ τ mesh ↔
      ∃ hne : mesh.Nonempty, 0 < τ ∧ (∀ T ∈ mesh, IsShapeRegularTriangle σ T) ∧
        ∀ T ∈ mesh, meshWidth (mesh.image (·.closedInterior)) (hne.image _) ≤
          τ * Metric.diam T.closedInterior := by
  refine exists_congr fun hne ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun T _ ↦ ?_
  rw [meshWidth, Finset.sup'_image]
  rfl

/-- Monotonicity of `IsQuasiUniformTriangulation` in `(σ, τ)`. -/
theorem IsQuasiUniformTriangulation.mono {σ₁ σ₂ τ₁ τ₂ : ℝ}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (h : IsQuasiUniformTriangulation σ₁ τ₁ mesh)
    (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) : IsQuasiUniformTriangulation σ₂ τ₂ mesh := by
  obtain ⟨hne, hτ1, hreg, hdiam⟩ := isQuasiUniformTriangulation_iff.mp h
  exact isQuasiUniformTriangulation_iff.mpr ⟨hne, hτ1.trans_le hτ,
    fun T hT ↦ (hreg T hT).mono hσ,
    fun T₁ h₁ T₂ h₂ ↦ (hdiam T₁ h₁ T₂ h₂).trans
      (mul_le_mul_of_nonneg_right hτ Metric.diam_nonneg)⟩

/-- Every quasi-uniform triangulation satisfies `1 ≤ τ`. -/
theorem IsQuasiUniformTriangulation.one_le_tau {σ τ : ℝ}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (h : IsQuasiUniformTriangulation σ τ mesh) :
    1 ≤ τ := by
  obtain ⟨⟨T, hT⟩, _, _, hdiam⟩ := isQuasiUniformTriangulation_iff.mp h
  have hpos := TriangleSobolev.diam_closedInterior_pos T
  have hle := hdiam T hT T hT
  nlinarith

/-- Forward operator norm bound `‖triangleLinearEquiv T‖ ≤ √2 * Metric.diam T.closedInterior`. -/
theorem norm_triangleLinearEquiv_le (T : Affine.Triangle ℝ Vec2) :
    ‖(triangleLinearEquiv T : Vec2 →L[ℝ] Vec2)‖ ≤ Real.sqrt 2 * Metric.diam T.closedInterior := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖triangleLinearEquiv T x‖ ≤ Real.sqrt 2 * Metric.diam T.closedInterior * ‖x‖
  rw [triangleLinearEquiv_apply_eq]
  have h1 : ‖T.points 1 - T.points 0‖ ≤ Metric.diam T.closedInterior := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_diam_of_mem T.isCompact_closedInterior.isBounded
      (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 1)
  have h2 : ‖T.points 2 - T.points 0‖ ≤ Metric.diam T.closedInterior := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_diam_of_mem T.isCompact_closedInterior.isBounded
      (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 2)
  have hsum_abs : |x 0| + |x 1| ≤ Real.sqrt 2 * ‖x‖ := by
    have hsq : (|x 0| + |x 1|) ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_eq_coord_sum]
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc ‖x 0 • (T.points 1 - T.points 0) + x 1 • (T.points 2 - T.points 0)‖
      ≤ ‖x 0 • (T.points 1 - T.points 0)‖ + ‖x 1 • (T.points 2 - T.points 0)‖ :=
        norm_add_le _ _
    _ = |x 0| * ‖T.points 1 - T.points 0‖ + |x 1| * ‖T.points 2 - T.points 0‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |x 0| * Metric.diam T.closedInterior + |x 1| * Metric.diam T.closedInterior := by
        gcongr
    _ = (|x 0| + |x 1|) * Metric.diam T.closedInterior := by ring
    _ ≤ (Real.sqrt 2 * ‖x‖) * Metric.diam T.closedInterior := by gcongr
    _ = Real.sqrt 2 * Metric.diam T.closedInterior * ‖x‖ := by ring

/-- Inverse operator norm bound
`‖(triangleLinearEquiv T).symm‖ ≤ (√2 / 2) * diam(T) / area(T)`. -/
theorem norm_triangleLinearEquiv_symm_le (T : Affine.Triangle ℝ Vec2) :
    ‖((triangleLinearEquiv T).symm : Vec2 →L[ℝ] Vec2)‖ ≤
      (Real.sqrt 2 / 2) * Metric.diam T.closedInterior / volume.real T.closedInterior := by
  have hvol : 0 < volume.real T.closedInterior := TriangleSobolev.volume_real_closedInterior_pos T
  have hC_nn : 0 ≤ (Real.sqrt 2 / 2) * Metric.diam T.closedInterior /
      volume.real T.closedInterior := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun y ↦ ?_
  change ‖(triangleLinearEquiv T).symm y‖ ≤
    ((Real.sqrt 2 / 2) * Metric.diam T.closedInterior / volume.real T.closedInterior) * ‖y‖
  set v₁ : Vec2 := T.points 1 - T.points 0
  set v₂ : Vec2 := T.points 2 - T.points 0
  have hv1_le : ‖v₁‖ ≤ Metric.diam T.closedInterior := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_diam_of_mem T.isCompact_closedInterior.isBounded
      (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 1)
  have hv2_le : ‖v₂‖ ≤ Metric.diam T.closedInterior := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_diam_of_mem T.isCompact_closedInterior.isBounded
      (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 2)
  have hv1_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 ≤ (Metric.diam T.closedInterior) ^ 2 := by
    rw [← norm_sq_eq_coord_sum]
    exact pow_le_pow_left₀ (norm_nonneg _) hv1_le 2
  have hv2_sq : v₂ 0 ^ 2 + v₂ 1 ^ 2 ≤ (Metric.diam T.closedInterior) ^ 2 := by
    rw [← norm_sq_eq_coord_sum]
    exact pow_le_pow_left₀ (norm_nonneg _) hv2_le 2
  have hdet_abs : |triDet T| = 2 * volume.real T.closedInterior := by
    rw [← det_triangleLinearEquiv_eq]; exact abs_det_triangleLinearEquiv T
  have hdet_sq : (triDet T) ^ 2 = (2 * volume.real T.closedInterior) ^ 2 := by
    rw [← sq_abs (triDet T), hdet_abs]
  have hsq : ‖(triangleLinearEquiv T).symm y‖ ^ 2 ≤
      (((Real.sqrt 2 / 2) * Metric.diam T.closedInterior / volume.real T.closedInterior) *
        ‖y‖) ^ 2 := by
    rw [norm_sq_eq_coord_sum, triangleLinearEquiv_symm_apply_eq, det_triangleLinearEquiv_eq,
      vec2_zero, vec2_one]
    have hcs1 : (v₂ 1 * y 0 - v₂ 0 * y 1) ^ 2 ≤
        (v₂ 0 ^ 2 + v₂ 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [sq_nonneg (v₂ 1 * y 1 + v₂ 0 * y 0)]
    have hcs2 : (-v₁ 1 * y 0 + v₁ 0 * y 1) ^ 2 ≤
        (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [sq_nonneg (v₁ 1 * y 1 + v₁ 0 * y 0)]
    have hnum_le : (v₂ 1 * y 0 - v₂ 0 * y 1) ^ 2 + (-v₁ 1 * y 0 + v₁ 0 * y 1) ^ 2 ≤
        2 * (Metric.diam T.closedInterior) ^ 2 * ‖y‖ ^ 2 := by
      have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := (norm_sq_eq_coord_sum y).symm
      rw [hy_sq] at hcs1 hcs2
      have h1 : (v₂ 0 ^ 2 + v₂ 1 ^ 2) * ‖y‖ ^ 2 ≤
          (Metric.diam T.closedInterior) ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv2_sq (sq_nonneg _)
      have h2 : (v₁ 0 ^ 2 + v₁ 1 ^ 2) * ‖y‖ ^ 2 ≤
          (Metric.diam T.closedInterior) ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv1_sq (sq_nonneg _)
      linarith
    have hrhs : (((Real.sqrt 2 / 2) * Metric.diam T.closedInterior / volume.real T.closedInterior) *
          ‖y‖) ^ 2 =
        (2 * (Metric.diam T.closedInterior) ^ 2 * ‖y‖ ^ 2) / (triDet T) ^ 2 := by
      rw [hdet_sq]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hvol.ne']
      rw [hsqrt2]
    have hv1_0 : v₁ 0 = T.points 1 0 - T.points 0 0 := rfl
    have hv1_1 : v₁ 1 = T.points 1 1 - T.points 0 1 := rfl
    have hv2_0 : v₂ 0 = T.points 2 0 - T.points 0 0 := rfl
    have hv2_1 : v₂ 1 = T.points 2 1 - T.points 0 1 := rfl
    rw [hv1_0, hv1_1, hv2_0, hv2_1] at hnum_le
    rw [hrhs, div_pow, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_nn (norm_nonneg y)) hsq

/-- Shape-regular inverse operator norm bound
`‖(triangleLinearEquiv T).symm‖ ≤ (√2 / 2) * σ / diam(T)`. -/
theorem norm_triangleLinearEquiv_symm_le_of_isShapeRegular (T : Affine.Triangle ℝ Vec2) {σ : ℝ}
    (hσ : IsShapeRegularTriangle σ T) :
    ‖((triangleLinearEquiv T).symm : Vec2 →L[ℝ] Vec2)‖ ≤
      (Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior := by
  have hd : 0 < Metric.diam T.closedInterior := TriangleSobolev.diam_closedInterior_pos T
  have hvol : 0 < volume.real T.closedInterior := TriangleSobolev.volume_real_closedInterior_pos T
  refine (norm_triangleLinearEquiv_symm_le T).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ hvol hd]
  nlinarith [hσ.2]

end ShapeRegularity

/-! ### 5. Two-Sided Affine Pullback Scaling in `W^{m, 2}` -/

section SobolevPullback

private theorem eLpNorm_iteratedFDeriv_comp_affine_le
    (e : Vec2 ≃L[ℝ] Vec2) (c : Vec2) (f : Vec2 → ℝ) (s : Set Vec2) (k : ℕ)
    (hm : AEStronglyMeasurable (iteratedFDeriv ℝ k (fun x ↦ f (e x + c)))
      (volume.restrict ((fun x ↦ e x + c) ⁻¹' s))) :
    eLpNorm (iteratedFDeriv ℝ k (fun x ↦ f (e x + c))) 2
        (volume.restrict ((fun x ↦ e x + c) ⁻¹' s)) ≤
      ENNReal.ofReal (‖(e : Vec2 →L[ℝ] Vec2)‖ ^ k) *
        (ENNReal.ofReal |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
          eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s)) := by
  have hfun : (fun x ↦ f (e x + c)) = (fun y ↦ f (y + c)) ∘ e := rfl
  have hpre : (fun x ↦ e x + c) ⁻¹' s = e ⁻¹' ((fun y ↦ y + c) ⁻¹' s) := rfl
  have hstep := e.eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le volume
    (fun y ↦ f (y + c)) (s := (fun y ↦ y + c) ⁻¹' s) k 2 (hfun ▸ hpre ▸ hm)
  have hshift : eLpNorm (iteratedFDeriv ℝ k (fun y ↦ f (y + c))) 2
      (volume.restrict ((fun y ↦ y + c) ⁻¹' s)) =
      eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s) := by
    have hEq : iteratedFDeriv ℝ k (fun y ↦ f (y + c)) =
        (iteratedFDeriv ℝ k f) ∘ (fun y ↦ y + c) := by
      ext y m; simp [iteratedFDeriv_comp_add_right]
    rw [hEq]
    exact (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) (iteratedFDeriv ℝ k f) 2 s
  simpa only [hfun, hpre, hshift] using hstep

private theorem det_inv_rpow_half_eq (e : Vec2 ≃L[ℝ] Vec2) :
    (ENNReal.ofReal |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal).toReal =
      |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2) := by
  have htwo : ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 := by simp
  rw [htwo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem exists_pullback_affine_smooth {U V : Opens Vec2}
    (e : Vec2 ≃L[ℝ] Vec2) (c : Vec2)
    (hUV : (U : Set Vec2) = (fun x ↦ e x + c) ⁻¹' (V : Set Vec2))
    (m : ℕ) {g : Vec2 → ℝ} (hg : ContDiffOn ℝ m g V) (u' : TauCeti.Wkp volume V 2 m)
    (hu' : (TauCeti.Wkp.value m u' : Vec2 → ℝ) =ᵐ[volume.restrict V] g) :
    ∃ w' : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m w' : Vec2 → ℝ) =ᵐ[volume.restrict U] (fun x ↦ g (e x + c)) ∧
      ∀ i (him : i ≤ m), sobolevSeminorm U i m him w' ≤
        ‖(e : Vec2 →L[ℝ] Vec2)‖ ^ i *
          |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2) *
          sobolevSeminorm V i m him u' := by
  have hmaps : MapsTo (fun x ↦ e x + c) (U : Set _) (V : Set _) := fun x hx ↦ by
    rw [hUV] at hx; exact hx
  have hfac_ne_top : ENNReal.ofReal |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^
      ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hgcomp : ContDiffOn ℝ m (fun x ↦ g (e x + c)) U :=
    hg.comp (e.contDiff.add contDiff_const).contDiffOn hmaps
  have hle_meas : ∀ i ≤ m, AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
      (volume.restrict (U : Set _)) ∧
      eLpNorm (iteratedFDeriv ℝ i (fun x ↦ g (e x + c))) 2 (volume.restrict (U : Set _)) ≤
        ENNReal.ofReal (‖(e : Vec2 →L[ℝ] Vec2)‖ ^ i) *
          (ENNReal.ofReal |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^
            ((1 : ℝ≥0∞) / 2).toReal *
            eLpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (V : Set _))) := by
    intro i hi
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
        (volume.restrict (U : Set _)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hgcomp U.isOpen
        (by exact_mod_cast hi)).aestronglyMeasurable U.isOpen.measurableSet
    have hle := eLpNorm_iteratedFDeriv_comp_affine_le e c g V i (hUV ▸ hmeas)
    rw [← hUV] at hle
    exact ⟨hmeas, hle⟩
  have hmem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (fun x ↦ g (e x + c))) 2
      (volume.restrict (U : Set _)) := fun i hi ↦ by
    have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i hi
    exact lt_of_le_of_lt (hle_meas i hi).2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hfac_ne_top.lt_top hmemV.eLpNorm_lt_top))
  obtain ⟨w', hw'⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
    (mu := volume) (Omega := U) (p := 2) m hgcomp hmem
  refine ⟨w', hw', fun i him ↦ ?_⟩
  rw [sobolevSeminorm_of_contDiffOn U i m him w' hgcomp hw',
    sobolevSeminorm_of_contDiffOn V i m him u' hg hu']
  have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i him
  have hrhs_ne_top : ENNReal.ofReal (‖(e : Vec2 →L[ℝ] Vec2)‖ ^ i) *
      (ENNReal.ofReal |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
        eLpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (V : Set _))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hfac_ne_top hmemV.eLpNorm_ne_top)
  have htr := ENNReal.toReal_mono hrhs_ne_top (hle_meas i him).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) i), det_inv_rpow_half_eq e] at htr
  simpa only [lpNorm, mul_assoc] using htr

private theorem exists_pullback_affine_forward {U V : Opens Vec2}
    (e : Vec2 ≃L[ℝ] Vec2) (c : Vec2)
    (hUV : (U : Set Vec2) = (fun x ↦ e x + c) ⁻¹' (V : Set Vec2))
    (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    ∃ w : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict U]
        (fun x ↦ TauCeti.Wkp.value m u (e x + c)) ∧
      ∀ k (hkm : k ≤ m),
        sobolevSeminorm U k m hkm w ≤
          ‖(e : Vec2 →L[ℝ] Vec2)‖ ^ k *
            |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2) *
            sobolevSeminorm V k m hkm u := by
  have hqmp := qmp_affine_restrict e c hUV
  let D : ℝ := |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := V) (p := 2) (by norm_num) m u
  choose w hw hwnorm using fun j ↦
    exists_pullback_affine_smooth e c hUV m ((hf j).of_le (by simp)) (v j) (hvf j)
  let K : ℝ := ∑ i : Fin (m + 1), (‖(e : Vec2 →L[ℝ] Vec2)‖ ^ i.1 * D) ^ 2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ∀ j l, ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := by
    intro j l
    have hfg : ContDiffOn ℝ m (fun x ↦ f j x - f l x) V := ((hf j).sub (hf l)).of_le (by simp)
    have hval_sub : (TauCeti.Wkp.value m (v j - v l) : Vec2 → ℝ) =ᵐ[volume.restrict V]
        (fun x ↦ f j x - f l x) := by
      have hs : TauCeti.Wkp.value m (v j - v l) =
          TauCeti.Wkp.value m (v j) - TauCeti.Wkp.value m (v l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (v j) (v l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (v j)) (TauCeti.Wkp.value m (v l)),
        hvf j, hvf l] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    obtain ⟨wsub, hwsub, hsub_bound⟩ :=
      exists_pullback_affine_smooth e c hUV m hfg (v j - v l) hval_sub
    have hw_eq : w j - w l = wsub := by
      apply TauCeti.Wkp.ext m; apply Lp.ext
      have hs : TauCeti.Wkp.value m (w j - w l) =
          TauCeti.Wkp.value m (w j) - TauCeti.Wkp.value m (w l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (w j) (w l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (w j)) (TauCeti.Wkp.value m (w l)),
        hw j, hw l, hwsub] with x hx h1 h2 h3
      rw [hx, Pi.sub_apply, h1, h2, h3]
    rw [hw_eq]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [norm_sq_eq_sum_sobolevSeminorm_sq U m wsub, mul_pow, Real.sq_sqrt hK0, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hsub_bound i.1 (Nat.le_of_lt_succ i.2)).trans
      (mul_le_mul_of_nonneg_left (sobolevSeminorm_le_norm V i.1 m (Nat.le_of_lt_succ i.2) _)
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) hD_nn))
    simpa [mul_pow, D] using pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hi 2
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hvlim.cauchySeq (ε / (√K + 1)) (by positivity)
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    have hvl := hN j hj l hl; rw [dist_eq_norm] at hvl ⊢
    calc ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := hdiff j l
      _ ≤ (√K + 1) * ‖v j - v l‖ := by gcongr; linarith
      _ < (√K + 1) * (ε / (√K + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨w0, hw0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hval_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (w j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m w0)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := 2) m).continuous.tendsto w0).comp hw0
  have hv_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (v j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m u)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := V) (p := 2) m).continuous.tendsto u).comp hvlim
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hval_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hval_ae : (TauCeti.Wkp.value m w0 : Vec2 → ℝ) =ᵐ[volume.restrict U]
      (fun x ↦ TauCeti.Wkp.value m u (e x + c)) := by
    filter_upwards [h2, hqmp.ae h1, ae_all_iff.mpr hw,
      ae_all_iff.mpr fun j ↦ hqmp.ae (hvf j)] with x hx2 hx1 hwx hfx
    exact tendsto_nhds_unique (hx2.congr fun j ↦ hwx (ns (ms j)))
      ((hx1.comp hms.tendsto_atTop).congr fun j ↦ hfx (ns (ms j)))
  refine ⟨w0, hval_ae, fun k hkm ↦ ?_⟩
  have htL := ((continuous_sobolevSeminorm U k m hkm).tendsto w0).comp hw0
  have htR : Filter.Tendsto
      (fun j ↦ ‖(e : Vec2 →L[ℝ] Vec2)‖ ^ k * D * sobolevSeminorm V k m hkm (v j))
      Filter.atTop
      (nhds (‖(e : Vec2 →L[ℝ] Vec2)‖ ^ k * D * sobolevSeminorm V k m hkm u)) :=
    tendsto_const_nhds.mul (((continuous_sobolevSeminorm V k m hkm).tendsto u).comp hvlim)
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall fun j ↦ hwnorm j k hkm)

/-- **Two-sided affine `W^{m, 2}` pullback scaling on triangles**: every `u ∈ W^{m, 2}(T^\circ)`
pulls back along `triangleAffineEquiv T` to `w ∈ W^{m, 2}(\widehat{T}^\circ)` with two-sided
`sobolevSeminorm` bounds in `‖triangleLinearEquiv T‖`, `‖(triangleLinearEquiv T).symm‖`, and
`|det| = 2 * volume.real T.closedInterior`. -/
theorem exists_pullback_triangle_Wkp (T : Affine.Triangle ℝ Vec2) (m : ℕ)
    (u : TauCeti.Wkp volume (triInteriorOpen T) 2 m) :
    ∃ w : TauCeti.Wkp volume refTriOpen 2 m,
      (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
        (fun x ↦ TauCeti.Wkp.value m u (triangleAffineEquiv T x)) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm refTriOpen k m hkm w ≤
          ‖(triangleLinearEquiv T : Vec2 →L[ℝ] Vec2)‖ ^ k *
            (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (triInteriorOpen T) k m hkm u) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm (triInteriorOpen T) k m hkm u ≤
          ‖((triangleLinearEquiv T).symm : Vec2 →L[ℝ] Vec2)‖ ^ k *
            (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
            sobolevSeminorm refTriOpen k m hkm w) := by
  let e := triangleLinearEquiv T
  let c : Vec2 := T.points 0
  have hfun : ∀ x, e x + c = triangleAffineEquiv T x := fun x ↦ by
    rw [triangleAffineEquiv_apply, add_comm]
  have hUV : (refTriOpen : Set Vec2) =
      (fun x ↦ e x + c) ⁻¹' (triInteriorOpen T : Set Vec2) := by
    have hEq : (fun x ↦ e x + c) = triangleAffineEquiv T := funext hfun
    rw [hEq, coe_triInteriorOpen, preimage_triangleAffineEquiv_interior]
  obtain ⟨w, hw_ae, hfwd⟩ := exists_pullback_affine_forward e c hUV m u
  have hVU : (triInteriorOpen T : Set Vec2) =
      (fun y ↦ e.symm y + (-e.symm c)) ⁻¹' (refTriOpen : Set Vec2) := by
    ext y
    simp only [mem_preimage, hUV, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply,
      neg_add_cancel_right]
  obtain ⟨u', hu'_ae, hrev⟩ := exists_pullback_affine_forward e.symm (-e.symm c) hVU m w
  have hqmp_inv := qmp_affine_restrict e.symm (-e.symm c) hVU
  have hu'_eq : u' = u := by
    apply TauCeti.Wkp.ext m; apply Lp.ext
    filter_upwards [hu'_ae, hqmp_inv.ae hw_ae] with y h1 h2
    have hc : e (e.symm y + (-e.symm c)) + c = y := by simp [map_add, map_neg]
    rw [hc] at h2; exact h1.trans h2
  rw [hu'_eq] at hrev
  have hdet_abs : |LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2)| = 2 * volume.real T.closedInterior :=
    abs_det_triangleLinearEquiv T
  have hJ : 0 < 2 * volume.real T.closedInterior := by
    linarith [TriangleSobolev.volume_real_closedInterior_pos T]
  have hdet_inv : |(LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2) =
      (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) := by
    rw [abs_inv, hdet_abs, Real.inv_rpow hJ.le, ← Real.rpow_neg hJ.le, neg_div]
  have hdet_symm_inv : |(LinearMap.det (e.symm : Vec2 →ₗ[ℝ] Vec2))⁻¹| ^ ((1 : ℝ) / 2) =
      (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) := by
    have hmul := LinearMap.det_comp (e : Vec2 →ₗ[ℝ] Vec2) (e.symm : Vec2 →ₗ[ℝ] Vec2)
    have hcomp : (e : Vec2 →ₗ[ℝ] Vec2).comp (e.symm : Vec2 →ₗ[ℝ] Vec2) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id] at hmul
    have hsymm : LinearMap.det (e.symm : Vec2 →ₗ[ℝ] Vec2) =
        (LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2))⁻¹ := eq_inv_of_mul_eq_one_right hmul.symm
    rw [hsymm, inv_inv, hdet_abs]
  have hw_ae' : (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
      (fun x ↦ TauCeti.Wkp.value m u (triangleAffineEquiv T x)) :=
    hw_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [← hfun x]; exact hx
  refine ⟨w, hw_ae', fun k hkm ↦ ?_, fun k hkm ↦ ?_⟩
  · refine (hfwd k hkm).trans_eq ?_
    rw [hdet_inv]
  · refine (hrev k hkm).trans_eq ?_
    rw [hdet_symm_inv]

/-- Shape-regular two-sided affine `W^{m, 2}` pullback scaling in terms of `diam(T)`, `area(T)`,
and shape-regularity constant `σ`. -/
theorem exists_pullback_triangle_Wkp_of_isShapeRegular (T : Affine.Triangle ℝ Vec2) {σ : ℝ}
    (hσ : IsShapeRegularTriangle σ T) (m : ℕ)
    (u : TauCeti.Wkp volume (triInteriorOpen T) 2 m) :
    ∃ w : TauCeti.Wkp volume refTriOpen 2 m,
      (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
        (fun x ↦ TauCeti.Wkp.value m u (triangleAffineEquiv T x)) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm refTriOpen k m hkm w ≤
          (Real.sqrt 2 * Metric.diam T.closedInterior) ^ k *
            (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (triInteriorOpen T) k m hkm u) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm (triInteriorOpen T) k m hkm u ≤
          ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
            (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
            sobolevSeminorm refTriOpen k m hkm w) := by
  obtain ⟨w, hw_ae, hfwd, hrev⟩ := exists_pullback_triangle_Wkp T m u
  refine ⟨w, hw_ae, fun k hkm ↦ (hfwd k hkm).trans ?_, fun k hkm ↦ (hrev k hkm).trans ?_⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_triangleLinearEquiv_le T) k
    have _h2 : 0 ≤ (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_nonneg (by linarith [TriangleSobolev.volume_real_closedInterior_pos T]) _
    gcongr
    exact sobolevSeminorm_nonneg _ _ _ _ _
  · have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_triangleLinearEquiv_symm_le_of_isShapeRegular T hσ) k
    have _h2 : 0 ≤ (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (by linarith [TriangleSobolev.volume_real_closedInterior_pos T]) _
    gcongr
    exact sobolevSeminorm_nonneg _ _ _ _ _

end SobolevPullback

/-! ### 6. Positive and Negative Shape-Regularity Witnesses -/

section Witnesses

/-- Exact diameter `√2` of the reference triangle `refTriangle2D`. -/
@[simp]
theorem diam_refTriangle2D_closedInterior :
    Metric.diam refTriangle2D.closedInterior = Real.sqrt 2 := by
  rw [diam_closedInterior_eq_max_edge]
  have hd01 : dist (refTriangle2D.points 0) (refTriangle2D.points 1) = 1 := by
    rw [dist_eq_norm]
    have hsq : ‖refTriangle2D.points 0 - refTriangle2D.points 1‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_coord_sum]; simp [refTriangle2D_points_zero, refTriangle2D_points_one]
    nlinarith [norm_nonneg (refTriangle2D.points 0 - refTriangle2D.points 1)]
  have hd02 : dist (refTriangle2D.points 0) (refTriangle2D.points 2) = 1 := by
    rw [dist_eq_norm]
    have hsq : ‖refTriangle2D.points 0 - refTriangle2D.points 2‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_coord_sum]; simp [refTriangle2D_points_zero, refTriangle2D_points_two]
    nlinarith [norm_nonneg (refTriangle2D.points 0 - refTriangle2D.points 2)]
  have hd12 : dist (refTriangle2D.points 1) (refTriangle2D.points 2) = Real.sqrt 2 := by
    rw [dist_eq_norm]
    have hsq : ‖refTriangle2D.points 1 - refTriangle2D.points 2‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [norm_sq_eq_coord_sum, Real.sq_sqrt (by norm_num)]
      simp [refTriangle2D_points_one, refTriangle2D_points_two]; norm_num
    nlinarith [norm_nonneg (refTriangle2D.points 1 - refTriangle2D.points 2), Real.sqrt_nonneg 2]
  have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [hd01, hd02, hd12, max_eq_left h1_le, max_eq_right h1_le]

/-- Exact Lebesgue area `1 / 2` of the reference triangle `refTriangle2D`. -/
@[simp]
theorem volume_real_refTriangle2D_closedInterior :
    volume.real refTriangle2D.closedInterior = 1 / 2 := by
  rw [← volume_real_interior_eq_triArea, interior_refTriangle2D_closedInterior,
    Measure.real, volume_refTriOpen, ENNReal.toReal_ofReal (by norm_num)]

/-- Positive witness: `refTriangle2D` is `4`-shape-regular with `diam = √2`, `volume.real = 1/2`. -/
theorem isShapeRegularTriangle_refTriangle2D :
    IsShapeRegularTriangle 4 refTriangle2D := by
  rw [isShapeRegularTriangle_iff, diam_refTriangle2D_closedInterior,
    volume_real_refTriangle2D_closedInterior, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Positive witness: `{refTriangle2D}` is `(4, 1)`-quasi-uniform. -/
theorem isQuasiUniformTriangulation_refTriangle2D :
    IsQuasiUniformTriangulation 4 1 {refTriangle2D} := by
  rw [isQuasiUniformTriangulation_iff]
  refine ⟨Finset.singleton_nonempty _, one_pos, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hT]; exact isShapeRegularTriangle_refTriangle2D
  · rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂, one_mul]

/-- Narrow needle triangle `![vec2 0 0, vec2 1 0, vec2 0 ε]` for `ε ≠ 0`. -/
def needleTriangle2D {ε : ℝ} (hε : ε ≠ 0) : Affine.Triangle ℝ Vec2 where
  points := ![vec2 0 0, vec2 1 0, vec2 0 ε]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![vec2 0 0, vec2 1 0, vec2 0 ε] 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hg
    have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
    simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    fin_cases j
    · simpa using h0
    · have hg1 : g 1 * ε = 0 := by simpa using h1
      exact (mul_eq_zero.mp hg1).resolve_right hε

@[simp]
theorem needleTriangle2D_points_zero {ε : ℝ} (hε : ε ≠ 0) :
    (needleTriangle2D hε).points 0 = vec2 0 0 := by rfl

@[simp]
theorem needleTriangle2D_points_one {ε : ℝ} (hε : ε ≠ 0) :
    (needleTriangle2D hε).points 1 = vec2 1 0 := by rfl

@[simp]
theorem needleTriangle2D_points_two {ε : ℝ} (hε : ε ≠ 0) :
    (needleTriangle2D hε).points 2 = vec2 0 ε := by rfl

/-- Exact area `ε / 2` of the narrow needle triangle `needleTriangle2D` for `0 < ε`. -/
theorem volume_real_needleTriangle2D_closedInterior {ε : ℝ} (hε : 0 < ε) :
    volume.real (needleTriangle2D hε.ne').closedInterior = ε / 2 := by
  rw [← SimplexSpline.triArea_eq_volume_real (needleTriangle2D hε.ne'),
    SimplexSpline.triArea_def, SimplexSpline.signedArea_def]
  simp only [needleTriangle2D_points_zero, needleTriangle2D_points_one, needleTriangle2D_points_two,
    vec2_zero, vec2_one, sub_zero, mul_zero, sub_self]
  rw [abs_of_pos (by positivity)]
  ring

/-- Negative witness: `needleTriangle2D` fails `σ`-shape-regularity if `0 < ε` and `σ * ε < 2`. -/
theorem not_isShapeRegularTriangle_needleTriangle2D {σ ε : ℝ} (hε : 0 < ε) (hσ : σ * ε < 2) :
    ¬ IsShapeRegularTriangle σ (needleTriangle2D hε.ne') := by
  intro ⟨_, hle⟩
  have hd_ge : 1 ≤ Metric.diam (needleTriangle2D hε.ne').closedInterior := by
    have hdist : dist ((needleTriangle2D hε.ne').points 0) ((needleTriangle2D hε.ne').points 1) =
        1 := by
      rw [dist_eq_norm]
      have hsq : ‖(needleTriangle2D hε.ne').points 0 -
          (needleTriangle2D hε.ne').points 1‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_eq_coord_sum]; simp
      nlinarith [norm_nonneg ((needleTriangle2D hε.ne').points 0 -
        (needleTriangle2D hε.ne').points 1)]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (needleTriangle2D hε.ne').isCompact_closedInterior.isBounded
      ((needleTriangle2D hε.ne').point_mem_closedInterior 0)
      ((needleTriangle2D hε.ne').point_mem_closedInterior 1)
  have hsq : 1 ≤ (Metric.diam (needleTriangle2D hε.ne').closedInterior) ^ 2 := by nlinarith
  rw [volume_real_needleTriangle2D_closedInterior hε] at hle
  linarith

/-- For every `σ : ℝ`, there exists a planar triangle failing `IsShapeRegularTriangle σ`. -/
theorem exists_not_isShapeRegularTriangle (σ : ℝ) :
    ∃ T : Affine.Triangle ℝ Vec2, ¬ IsShapeRegularTriangle σ T := by
  rcases le_or_gt σ 0 with hσ | hσ
  · exact ⟨needleTriangle2D one_ne_zero, fun h ↦ hσ.not_gt h.1⟩
  · let ε : ℝ := 1 / (σ + 1)
    have hε : 0 < ε := by positivity
    have hlt : σ * ε < 2 := by
      dsimp [ε]
      rw [mul_one_div, div_lt_iff₀ (by linarith)]
      linarith
    exact ⟨needleTriangle2D hε.ne', not_isShapeRegularTriangle_needleTriangle2D hε hlt⟩

/-- For every `(σ, τ)`, there exists a nonempty mesh failing `IsQuasiUniformTriangulation σ τ`. -/
theorem exists_not_isQuasiUniformTriangulation (σ τ : ℝ) :
    ∃ mesh : Finset (Affine.Triangle ℝ Vec2),
      mesh.Nonempty ∧ ¬ IsQuasiUniformTriangulation σ τ mesh := by
  obtain ⟨T, hT⟩ := exists_not_isShapeRegularTriangle σ
  refine ⟨{T}, Finset.singleton_nonempty T, fun h ↦ ?_⟩
  exact hT ((isQuasiUniformTriangulation_iff.mp h).2.2.1 T (Finset.mem_singleton_self T))

end Witnesses

end PaperLib.FiniteElement

end
