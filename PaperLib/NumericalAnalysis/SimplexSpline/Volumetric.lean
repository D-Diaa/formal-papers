module

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.NumericalAnalysis.Approximation.BSpline

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volumetric Slice Simplex Splines

This module develops multivariate volumetric slice simplex splines
$M_\sigma(x) = \mathrm{vol}_d(\{y \in \mathbb{R}^d \mid (x, y) \in \Delta(\sigma)\}) /
\mathrm{vol}_{s+d}(\Delta(\sigma))$ for an $(s + d)$-simplex $\sigma \subset \mathbb{R}^{s + d}$
under orthogonal coordinate projection $\pi : \mathbb{R}^{s + d} \to \mathbb{R}^s$. We establish
the volume-preserving product split $\mathbb{R}^{s + d} \simeq_m \mathbb{R}^s \times \mathbb{R}^d$,
exact simplex volumes, nonnegativity, convex-hull support containment, Bochner integrability, the
Peano / Hermite–Genocchi integral identity via `Lagrange.simplexAverage`, unit normalization, lift
and knot-permutation invariance, the degree-0 indicator base case, and three concrete classical
examples (univariate linear and quadratic `BSpline.basis` bridges and a bivariate tent spline).

## Main declarations

* `SimplexSpline.projSlice`, `SimplexSpline.projFiber`, `SimplexSpline.liftCoord`,
  `SimplexSpline.sliceSet`, `SimplexSpline.splitEquiv`,
  `SimplexSpline.measurePreserving_splitEquiv`: coordinate projection, vertical lift, fiber
  slices, and volume-preserving product splitting of `EuclideanSpace ℝ (Fin (s + d))`.
* `SimplexSpline.volSimplexSpline`, `SimplexSpline.volume_real_closedSimplex`,
  `SimplexSpline.volume_real_closedSimplex_pos`, `SimplexSpline.volSimplexSpline_nonneg`,
  `SimplexSpline.volSimplexSpline_eq_zero_of_notMem_convexHull`: volumetric simplex spline,
  simplex volume positivity, nonnegativity, and convex-hull support containment.
* `SimplexSpline.integrable_mul_volSimplexSpline`, `SimplexSpline.integrable_volSimplexSpline`,
  `SimplexSpline.integral_mul_volSimplexSpline`, `SimplexSpline.integral_volSimplexSpline_eq_one`,
  `SimplexSpline.integral_mul_volSimplexSpline_eq_of_proj_perm`,
  `SimplexSpline.volSimplexSpline_degree_zero`: Bochner integrability, Peano / Hermite–Genocchi
  integral identity, unit integral, lift/permutation invariance, and degree-0 base case.
* `SimplexSpline.exists_volSimplexSpline_pos`, `SimplexSpline.exists_volSimplexSpline_zero`:
  non-vacuity and non-tautology witnesses in general dimension.
* `SimplexSpline.linearBSplineSimplex`, `SimplexSpline.volSimplexSpline_linearBSplineSimplex`,
  `SimplexSpline.quadraticBSplineSimplex`, `SimplexSpline.volSimplexSpline_quadraticBSplineSimplex`,
  `SimplexSpline.bivariateTentSimplex`, `SimplexSpline.volSimplexSpline_bivariateTentSimplex`,
  `SimplexSpline.volSimplexSpline_bivariateTentSimplex_peak`,
  `SimplexSpline.volSimplexSpline_bivariateTentSimplex_outside`: classical concrete examples.
-/

@[expose] public section

open Finset MeasureTheory Set WithLp
open scoped ENNReal Topology

namespace SimplexSpline

/-! ### 1. Coordinate projection, vertical lift, and measure-preserving product split -/

section CoordinateSplit

/-- Orthogonal coordinate projection `ℝ^(s + d) →L[ℝ] ℝ^s` extracting the first `s` coordinates
via `Fin.castAdd d`. -/
noncomputable def projSlice (s d : ℕ) :
    EuclideanSpace ℝ (Fin (s + d)) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ toLp 2 (fun i : Fin s ↦ z (Fin.castAdd d i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Definitional unfolding of `SimplexSpline.projSlice`. -/
theorem projSlice_def (s d : ℕ) :
    ⇑(projSlice s d) = fun z ↦ toLp 2 (fun i : Fin s ↦ z (Fin.castAdd d i)) := rfl

@[simp, grind =] theorem projSlice_apply (s d : ℕ) (z : EuclideanSpace ℝ (Fin (s + d)))
    (i : Fin s) : projSlice s d z i = z (Fin.castAdd d i) := rfl

/-- Complementary coordinate projection `ℝ^(s + d) →L[ℝ] ℝ^d` extracting the last `d` coordinates
via `Fin.natAdd s`. -/
noncomputable def projFiber (s d : ℕ) :
    EuclideanSpace ℝ (Fin (s + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ toLp 2 (fun j : Fin d ↦ z (Fin.natAdd s j))
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }

/-- Definitional unfolding of `SimplexSpline.projFiber`. -/
theorem projFiber_def (s d : ℕ) :
    ⇑(projFiber s d) = fun z ↦ toLp 2 (fun j : Fin d ↦ z (Fin.natAdd s j)) := rfl

@[simp, grind =] theorem projFiber_apply (s d : ℕ) (z : EuclideanSpace ℝ (Fin (s + d)))
    (j : Fin d) : projFiber s d z j = z (Fin.natAdd s j) := rfl

/-- Concatenates base coordinates `x ∈ ℝ^s` and fiber coordinates `y ∈ ℝ^d` into `ℝ^(s + d)`
via `Fin.addCases`. -/
noncomputable def liftCoord (s d : ℕ) (x : EuclideanSpace ℝ (Fin s))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (s + d)) :=
  toLp 2 (Fin.addCases (m := s) (n := d) (fun i ↦ x i) (fun j ↦ y j))

/-- Definitional unfolding of `SimplexSpline.liftCoord`. -/
theorem liftCoord_def (s d : ℕ) (x : EuclideanSpace ℝ (Fin s)) (y : EuclideanSpace ℝ (Fin d)) :
    liftCoord s d x y =
      toLp 2 (Fin.addCases (m := s) (n := d) (fun i ↦ x i) (fun j ↦ y j)) := rfl

@[simp, grind =] theorem liftCoord_castAdd (s d : ℕ) (x : EuclideanSpace ℝ (Fin s))
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin s) :
    liftCoord s d x y (Fin.castAdd d i) = x i := by simp [liftCoord_def]

@[simp, grind =] theorem liftCoord_natAdd (s d : ℕ) (x : EuclideanSpace ℝ (Fin s))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    liftCoord s d x y (Fin.natAdd s j) = y j := by simp [liftCoord_def]

@[simp, grind =] theorem projSlice_liftCoord (s d : ℕ) (x : EuclideanSpace ℝ (Fin s))
    (y : EuclideanSpace ℝ (Fin d)) : projSlice s d (liftCoord s d x y) = x := by ext i; simp

@[simp, grind =] theorem projFiber_liftCoord (s d : ℕ) (x : EuclideanSpace ℝ (Fin s))
    (y : EuclideanSpace ℝ (Fin d)) : projFiber s d (liftCoord s d x y) = y := by ext j; simp

@[simp, grind =] theorem liftCoord_projSlice (s d : ℕ) (z : EuclideanSpace ℝ (Fin (s + d))) :
    liftCoord s d (projSlice s d z) (projFiber s d z) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Vertical fiber slice of `S ⊆ ℝ^(s + d)` over `x ∈ ℝ^s`: `{y ∈ ℝ^d | liftCoord s d x y ∈ S}`. -/
def sliceSet (s d : ℕ) (S : Set (EuclideanSpace ℝ (Fin (s + d))))
    (x : EuclideanSpace ℝ (Fin s)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | liftCoord s d x y ∈ S}

/-- Definitional unfolding of `SimplexSpline.sliceSet`. -/
theorem sliceSet_def (s d : ℕ) (S : Set (EuclideanSpace ℝ (Fin (s + d))))
    (x : EuclideanSpace ℝ (Fin s)) : sliceSet s d S x = {y | liftCoord s d x y ∈ S} := rfl

@[simp, grind =] theorem mem_sliceSet_iff (s d : ℕ) (S : Set (EuclideanSpace ℝ (Fin (s + d))))
    (x : EuclideanSpace ℝ (Fin s)) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ sliceSet s d S x ↔ liftCoord s d x y ∈ S := Iff.rfl

private noncomputable def splitLinearIsometry (s d : ℕ) :
    EuclideanSpace ℝ (Fin (s + d)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d)) where
  toFun z := toLp 2 (projSlice s d z, projFiber s d z)
  invFun p := liftCoord s d p.ofLp.1 p.ofLp.2
  map_add' _ _ := by apply WithLp.ofLp_injective; apply Prod.ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; apply Prod.ext <;> simp
  left_inv z := liftCoord_projSlice s d z
  right_inv p := by
    apply WithLp.ofLp_injective
    exact Prod.ext (projSlice_liftCoord s d p.ofLp.1 p.ofLp.2)
      (projFiber_liftCoord s d p.ofLp.1 p.ofLp.2)
  norm_map' z := by
    change ‖toLp 2 (projSlice s d z, projFiber s d z)‖ = ‖z‖
    have hsq : ‖toLp 2 (projSlice s d z, projFiber s d z)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.norm_sq_eq, projSlice_apply,
        projFiber_apply]
      simpa using (Fin.sum_univ_add (fun k : Fin (s + d) ↦ z k ^ 2)).symm
    nlinarith [norm_nonneg (toLp 2 (projSlice s d z, projFiber s d z)), norm_nonneg z]

/-- Joint continuity of `(x, y) ↦ liftCoord s d x y`. -/
@[fun_prop] theorem continuous_liftCoord (s d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d) ↦
      liftCoord s d p.1 p.2) :=
  (splitLinearIsometry s d).symm.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin s))
      (EuclideanSpace ℝ (Fin d))).symm.continuous

/-- Fiberwise continuity of `y ↦ liftCoord s d x y` for fixed `x ∈ ℝ^s`. -/
@[fun_prop] theorem continuous_liftCoord_right (s d : ℕ) (x : EuclideanSpace ℝ (Fin s)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ liftCoord s d x y) :=
  (continuous_liftCoord s d).comp (continuous_const.prodMk continuous_id)

/-- Vertical slices of closed sets are closed. -/
theorem isClosed_sliceSet {s d : ℕ} {S : Set (EuclideanSpace ℝ (Fin (s + d)))}
    (hS : IsClosed S) (x : EuclideanSpace ℝ (Fin s)) : IsClosed (sliceSet s d S x) :=
  hS.preimage (continuous_liftCoord_right s d x)

/-- Vertical slices of measurable sets are measurable. -/
theorem measurableSet_sliceSet {s d : ℕ} {S : Set (EuclideanSpace ℝ (Fin (s + d)))}
    (hS : MeasurableSet S) (x : EuclideanSpace ℝ (Fin s)) : MeasurableSet (sliceSet s d S x) :=
  hS.preimage (continuous_liftCoord_right s d x).measurable

/-- Canonical measurable equivalence splitting `ℝ^(s + d)` into `ℝ^s × ℝ^d` via
`projSlice`, `projFiber`, and `liftCoord`. -/
noncomputable def splitEquiv (s d : ℕ) :
    EuclideanSpace ℝ (Fin (s + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d) where
  toFun z := (projSlice s d z, projFiber s d z)
  invFun p := liftCoord s d p.1 p.2
  left_inv := liftCoord_projSlice s d
  right_inv p := Prod.ext (projSlice_liftCoord s d p.1 p.2) (projFiber_liftCoord s d p.1 p.2)
  measurable_toFun := ((projSlice s d).continuous.prodMk (projFiber s d).continuous).measurable
  measurable_invFun := (continuous_liftCoord s d).measurable

/-- Definitional unfolding of `SimplexSpline.splitEquiv`. -/
theorem splitEquiv_def (s d : ℕ) :
    ⇑(splitEquiv s d) = fun z ↦ (projSlice s d z, projFiber s d z) := rfl

@[simp, grind =] theorem splitEquiv_apply (s d : ℕ) (z : EuclideanSpace ℝ (Fin (s + d))) :
    splitEquiv s d z = (projSlice s d z, projFiber s d z) := rfl

@[simp, grind =] theorem splitEquiv_symm_apply (s d : ℕ)
    (p : EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d)) :
    (splitEquiv s d).symm p = liftCoord s d p.1 p.2 := rfl

/-- The coordinate splitting equivalence `SimplexSpline.splitEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_splitEquiv (s d : ℕ) :
    MeasurePreserving (splitEquiv s d) volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin s))
    (EuclideanSpace ℝ (Fin d))).comp (splitLinearIsometry s d).measurePreserving

/-- The inverse coordinate splitting equivalence `(x, y) ↦ liftCoord s d x y` preserves
Lebesgue measure. -/
theorem measurePreserving_splitEquiv_symm (s d : ℕ) :
    MeasurePreserving (splitEquiv s d).symm volume volume :=
  (measurePreserving_splitEquiv s d).symm

end CoordinateSplit

/-! ### 2. Volumetric simplex spline, Peano identity, and invariance properties -/

section VolumetricSpline

/-- Volumetric slice simplex spline of an `(s + d)`-simplex `σ` in `ℝ^(s + d)` evaluated at
`x ∈ ℝ^s`: the ratio of the `d`-dimensional volume of the vertical fiber slice over `x` to the
`(s + d)`-dimensional volume of `σ.closedSimplex`. -/
noncomputable def volSimplexSpline {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  volume.real (sliceSet s d σ.closedSimplex x) / volume.real σ.closedSimplex

/-- Definitional unfolding of `SimplexSpline.volSimplexSpline`. -/
theorem volSimplexSpline_def {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    (x : EuclideanSpace ℝ (Fin s)) :
    volSimplexSpline σ x =
      volume.real (sliceSet s d σ.closedSimplex x) / volume.real σ.closedSimplex := rfl

private lemma det_coordLinear_ne_zero {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) : LinearMap.det σ.coordLinear ≠ 0 :=
  ((LinearMap.isUnit_iff_isUnit_det _).mp ((Module.End.isUnit_iff _).mpr
    ⟨σ.coordLinear_injective,
      LinearMap.injective_iff_surjective.mp σ.coordLinear_injective⟩)).ne_zero

private lemma setIntegral_closedSimplex_eq {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ z in σ.closedSimplex, g z =
      |LinearMap.det σ.coordLinear| * ∫ u in TauCeti.fullSimplex n, g (σ.coordMap u) := by
  rw [← σ.image_coordMap_fullSimplex,
    integral_image_eq_integral_abs_det_fderiv_smul volume (TauCeti.measurableSet_fullSimplex n)
      (fun u _ ↦ (σ.hasFDerivAt_coordMap u).hasFDerivWithinAt) σ.coordMap_injective.injOn g]
  exact integral_const_mul _ _

/-- Exact Lebesgue volume of a full-dimensional simplex `σ` in `ℝ^n`:
`volume.real σ.closedSimplex = |det(σ.coordLinear)| / n!`. -/
theorem volume_real_closedSimplex {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    volume.real σ.closedSimplex = |LinearMap.det σ.coordLinear| / (n.factorial : ℝ) := by
  have h1 := setIntegral_closedSimplex_eq σ (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, TauCeti.volume_real_fullSimplex] at h1
  rw [h1, div_eq_mul_inv]

/-- Every full-dimensional simplex `σ` in `ℝ^n` has strictly positive Lebesgue volume. -/
theorem volume_real_closedSimplex_pos {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    0 < volume.real σ.closedSimplex := by
  rw [volume_real_closedSimplex]
  exact div_pos (abs_pos.mpr (det_coordLinear_ne_zero σ)) (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- Global nonnegativity of `SimplexSpline.volSimplexSpline`. -/
theorem volSimplexSpline_nonneg {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ volSimplexSpline σ x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- If `x` lies outside the convex hull of the projected knots of `σ`, then the vertical fiber
slice `sliceSet s d σ.closedSimplex x` is empty. -/
theorem sliceSet_closedSimplex_eq_empty_of_notMem_convexHull {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    {x : EuclideanSpace ℝ (Fin s)}
    (hx : x ∉ convexHull ℝ (Set.range (fun i ↦ projSlice s d (σ.points i)))) :
    sliceSet s d σ.closedSimplex x = ∅ := by
  ext y; simp only [mem_sliceSet_iff, mem_empty_iff_false, iff_false]; intro hy; apply hx
  have himg : projSlice s d (liftCoord s d x y) ∈
      (projSlice s d : EuclideanSpace ℝ (Fin (s + d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin s)) ''
        σ.closedSimplex := ⟨liftCoord s d x y, hy, rfl⟩
  rw [projSlice_liftCoord, Affine.Simplex.closedSimplex_def, LinearMap.image_convexHull,
    ← Set.range_comp] at himg
  exact himg

/-- Support containment: `volSimplexSpline σ x = 0` outside the convex hull of the projected
knots `i ↦ projSlice s d (σ.points i)`. -/
theorem volSimplexSpline_eq_zero_of_notMem_convexHull {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    {x : EuclideanSpace ℝ (Fin s)}
    (hx : x ∉ convexHull ℝ (Set.range (fun i ↦ projSlice s d (σ.points i)))) :
    volSimplexSpline σ x = 0 := by
  rw [volSimplexSpline_def, sliceSet_closedSimplex_eq_empty_of_notMem_convexHull σ hx]; simp

private lemma projSlice_coordMap {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    (u : EuclideanSpace ℝ (Fin (s + d))) :
    projSlice s d (σ.coordMap u) =
      Lagrange.simplexBarycenter (fun i ↦ projSlice s d (σ.points i)) u := by
  rw [Affine.Simplex.coordMap_apply, Lagrange.simplexBarycenter_eq_add_sum_sub]
  simp only [map_add, map_sum, map_smul, map_sub]

private lemma integrable_indicator_liftCoord_of_compact {s d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (s + d)))} (hS : IsCompact S)
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : Continuous f) :
    Integrable (fun p : EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d) ↦
      S.indicator (fun z ↦ f (projSlice s d z)) ((splitEquiv s d).symm p)) (volume.prod volume) :=
  (measurePreserving_splitEquiv_symm s d).integrable_comp_emb
    (splitEquiv s d).symm.measurableEmbedding |>.mpr
    ((integrable_indicator_iff hS.isClosed.measurableSet).mpr
      ((hf.comp (projSlice s d).continuous).continuousOn.integrableOn_compact hS))

private lemma inner_integral_indicator_liftCoord {s d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (s + d)))} (hS : MeasurableSet S)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    (∫ y : EuclideanSpace ℝ (Fin d),
      S.indicator (fun z ↦ f (projSlice s d z)) (liftCoord s d x y)) =
      f x * volume.real (sliceSet s d S x) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
      S.indicator (fun z ↦ f (projSlice s d z)) (liftCoord s d x y)) =
      (sliceSet s d S x).indicator (fun _ ↦ f x) := by
    ext y; by_cases hy : liftCoord s d x y ∈ S <;> simp [hy]
  rw [hfun, integral_indicator (measurableSet_sliceSet hS x), setIntegral_const, smul_eq_mul,
    mul_comm]

private lemma integral_mul_volume_real_sliceSet {s d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (s + d)))} (hS : IsCompact S)
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : Continuous f) :
    ∫ x, f x * volume.real (sliceSet s d S x) = ∫ z in S, f (projSlice s d z) := by
  calc ∫ x, f x * volume.real (sliceSet s d S x)
      = ∫ x, ∫ y, S.indicator (fun z ↦ f (projSlice s d z)) (liftCoord s d x y) := by
        simp_rw [inner_integral_indicator_liftCoord hS.isClosed.measurableSet]
    _ = ∫ p : EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin d),
          S.indicator (fun z ↦ f (projSlice s d z)) ((splitEquiv s d).symm p)
            ∂(volume.prod volume) :=
        (integral_prod _ (integrable_indicator_liftCoord_of_compact hS hf)).symm
    _ = ∫ z, S.indicator (fun z ↦ f (projSlice s d z)) z :=
        (measurePreserving_splitEquiv_symm s d).integral_comp
          (splitEquiv s d).symm.measurableEmbedding _
    _ = ∫ z in S, f (projSlice s d z) := integral_indicator hS.isClosed.measurableSet

/-- Bochner integrability of `x ↦ f x * volSimplexSpline σ x` for any continuous `f : ℝ^s → ℝ`. -/
theorem integrable_mul_volSimplexSpline {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : Continuous f) :
    Integrable (fun x ↦ f x * volSimplexSpline σ x) := by
  have h1 :=
    (integrable_indicator_liftCoord_of_compact σ.isCompact_closedSimplex hf).integral_prod_left
  simp_rw [splitEquiv_symm_apply, inner_integral_indicator_liftCoord σ.measurableSet_closedSimplex]
    at h1
  simpa [volSimplexSpline_def, mul_div_assoc] using h1.div_const (volume.real σ.closedSimplex)

/-- Bochner integrability of `SimplexSpline.volSimplexSpline σ`. -/
theorem integrable_volSimplexSpline {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d)) :
    Integrable (volSimplexSpline σ) := by
  simpa using integrable_mul_volSimplexSpline σ continuous_const (f := fun _ ↦ (1 : ℝ))

/-- **Peano / Hermite–Genocchi integral identity for volumetric simplex splines**: for any
continuous `f : ℝ^s → ℝ`, integrating `f` against `volSimplexSpline σ` equals
`(s + d)! * Lagrange.simplexAverage f (fun i ↦ projSlice s d (σ.points i))`. -/
theorem integral_mul_volSimplexSpline {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : Continuous f) :
    ∫ x, f x * volSimplexSpline σ x =
      ((s + d).factorial : ℝ) *
        Lagrange.simplexAverage f (fun i ↦ projSlice s d (σ.points i)) := by
  have hchg : ∫ z in σ.closedSimplex, f (projSlice s d z) =
      |LinearMap.det σ.coordLinear| *
        Lagrange.simplexAverage f (fun i ↦ projSlice s d (σ.points i)) := by
    rw [setIntegral_closedSimplex_eq σ (fun z ↦ f (projSlice s d z)),
      Lagrange.simplexAverage_apply]
    simp_rw [projSlice_coordMap]
  have hdet : |LinearMap.det σ.coordLinear| ≠ 0 :=
    (abs_pos.mpr (det_coordLinear_ne_zero σ)).ne'
  have hfac : ((s + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp_rw [volSimplexSpline_def, ← mul_div_assoc]
  rw [integral_div, integral_mul_volume_real_sliceSet σ.isCompact_closedSimplex hf, hchg,
    volume_real_closedSimplex]
  field_simp [hdet, hfac]

/-- **Unit integral normalization**: the volumetric simplex spline integrates to `1` over `ℝ^s`. -/
theorem integral_volSimplexSpline_eq_one {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d)) :
    ∫ x, volSimplexSpline σ x = 1 := by
  have h := integral_mul_volSimplexSpline σ (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_mul, Lagrange.simplexAverage_const, smul_eq_mul, mul_one] at h
  rw [h, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- **Lift-invariance and knot-permutation invariance**: if two `(s + d)`-simplices `σ₁` and `σ₂`
have the same projected knots in `ℝ^s` up to a vertex permutation `e`, then their volumetric
simplex splines define the same functional on all continuous functions `f : ℝ^s → ℝ`. -/
theorem integral_mul_volSimplexSpline_eq_of_proj_perm {s d : ℕ}
    (σ₁ σ₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d))
    (e : Equiv.Perm (Fin (s + d + 1)))
    (hperm : ∀ i, projSlice s d (σ₂.points i) = projSlice s d (σ₁.points (e i)))
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : Continuous f) :
    ∫ x, f x * volSimplexSpline σ₁ x = ∫ x, f x * volSimplexSpline σ₂ x := by
  rw [integral_mul_volSimplexSpline σ₁ hf, integral_mul_volSimplexSpline σ₂ hf]
  have hcomp : (fun i ↦ projSlice s d (σ₂.points i)) =
      (fun i ↦ projSlice s d (σ₁.points i)) ∘ e := funext hperm
  rw [hcomp, Lagrange.simplexAverage_comp_perm]

/-- **Degree-0 base case**: when `d = 0`, the volumetric simplex spline of an `s`-simplex `T`
in `ℝ^s` is the normalized indicator function
`T.closedSimplex.indicator (fun _ ↦ (volume.real T.closedSimplex)⁻¹) x`. -/
theorem volSimplexSpline_degree_zero {s : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin s)) s) (x : EuclideanSpace ℝ (Fin s)) :
    volSimplexSpline (d := 0) T x =
      T.closedSimplex.indicator (fun _ ↦ (volume.real T.closedSimplex)⁻¹) x := by
  have hlift : ∀ y : EuclideanSpace ℝ (Fin 0), liftCoord s 0 x y = x := fun y ↦ by
    ext i; simpa using liftCoord_castAdd s 0 x y i
  have hvol0 : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [Measure.real, volume_euclideanSpace_eq_dirac (Fin 0),
      Measure.dirac_apply' _ MeasurableSet.univ]; simp
  rw [volSimplexSpline_def]
  by_cases hx : x ∈ T.closedSimplex
  · have hslice : sliceSet s 0 T.closedSimplex x = Set.univ := by ext y; simp [hlift y, hx]
    rw [hslice, hvol0, one_div, Set.indicator_of_mem hx]
  · have hslice : sliceSet s 0 T.closedSimplex x = ∅ := by ext y; simp [hlift y, hx]
    rw [hslice, Set.indicator_of_notMem hx]; simp

/-- Non-vacuity witness: for every full-dimensional simplex `σ`, `volSimplexSpline σ` is strictly
positive at some point `x ∈ ℝ^s`. -/
theorem exists_volSimplexSpline_pos {s d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d)) :
    ∃ x : EuclideanSpace ℝ (Fin s), 0 < volSimplexSpline σ x := by
  by_contra h; push Not at h
  have hzero : ∀ x, volSimplexSpline σ x = 0 :=
    fun x ↦ le_antisymm (h x) (volSimplexSpline_nonneg σ x)
  have h1 := integral_volSimplexSpline_eq_one σ
  simp_rw [hzero, integral_zero] at h1
  exact zero_ne_one h1

/-- Non-tautology witness: whenever `s ≥ 1`, for every `(s + d)`-simplex `σ` there exists a point
`x ∈ ℝ^s` where `volSimplexSpline σ x = 0`. -/
theorem exists_volSimplexSpline_zero {s d : ℕ} [NeZero s]
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (s + d))) (s + d)) :
    ∃ x : EuclideanSpace ℝ (Fin s), volSimplexSpline σ x = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin s)) :=
    convexHull ℝ (Set.range (fun i ↦ projSlice s d (σ.points i)))
  have hK : IsCompact K :=
    (Set.finite_range (fun i ↦ projSlice s d (σ.points i))).isCompact_convexHull ℝ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, NeZero.pos s⟩ (max R 0 + 1)
  have hx : x ∉ K := fun hxK ↦ by
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
    have hnorm : ‖x‖ = max R 0 + 1 := by
      simp [x, PiLp.norm_single, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  exact ⟨x, volSimplexSpline_eq_zero_of_notMem_convexHull σ hx⟩

end VolumetricSpline

/-! ### 3. Concrete classical examples and `[Nontrivial]` witnesses -/

section ConcreteExamples

private lemma volume_real_fin1_Icc (a b : ℝ) :
    volume.real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc a b} = max 0 (b - a) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc a b = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc a b} := rfl
  rw [Measure.real, ← hpre, he.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

private lemma linearMap_det_fin2 (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det L =
      L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma linearMap_det_fin3 (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det L =
      let v (j : Fin 3) := L (EuclideanSpace.single j 1)
      v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 2 1 * v 1 2 - v 1 0 * v 0 1 * v 2 2 +
        v 1 0 * v 2 1 * v 0 2 + v 2 0 * v 0 1 * v 1 2 - v 2 0 * v 1 1 * v 0 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma setIntegral_Icc_affine {a b : ℝ} (hab : a ≤ b) (c d : ℝ) :
    ∫ t in Set.Icc a b, (c * t + d) = (b - a) * (c * (a + b) / 2 + d) := by
  have hc : IntervalIntegrable (fun x : ℝ ↦ c * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hd : IntervalIntegrable (fun _ : ℝ ↦ d) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add hc hd, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_indicator_Icc_eq {a b : ℝ} {f g : ℝ → ℝ}
    (hsupp : ∀ u ∉ Set.Icc a b, f u = 0) (heq : ∀ u ∈ Set.Icc a b, f u = g u) :
    ∫ u : ℝ, f u = ∫ u in Set.Icc a b, g u := by
  have hfun : f = (Set.Icc a b).indicator g := by
    ext u; by_cases hu : u ∈ Set.Icc a b <;> simp [hu, hsupp, heq]
  rw [hfun, integral_indicator measurableSet_Icc]

private lemma integral_eq_affine_Icc {a b c d : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hsupp : ∀ u ∉ Set.Icc a b, f u = 0) (heq : ∀ u ∈ Set.Icc a b, f u = c * u + d) :
    ∫ u : ℝ, f u = (b - a) * (c * (a + b) / 2 + d) := by
  rw [integral_indicator_Icc_eq hsupp heq, setIntegral_Icc_affine hab]

private lemma integrableOn_Ioc_of_eq_affine {a b c d : ℝ} {f : ℝ → ℝ}
    (h : ∀ u ∈ Set.Ioc a b, f u = c * u + d) : IntegrableOn f (Set.Ioc a b) :=
  (((continuous_const.mul continuous_id).add continuous_const :
      Continuous fun u : ℝ ↦ c * u + d).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).congr_fun (fun u hu ↦ (h u hu).symm) measurableSet_Ioc

/-! #### Example 1: Univariate linear B-spline on knots `0, 1, 2` (`s = 1, d = 1`) -/

/-- Explicit `2`-simplex in `ℝ^2` with vertices `(0, 0)`, `(1, 1)`, `(2, 0)` projecting onto the
univariate knots `0, 1, 2`. -/
noncomputable def linearBSplineSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (1 + 1))) (1 + 1) :=
  Affine.Simplex.ofLinearIndependentSubZero
    (![toLp 2 ![0, 0], toLp 2 ![1, 1], toLp 2 ![2, 0]] : Fin 3 → EuclideanSpace ℝ (Fin (1 + 1)))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
      norm_num at h0 h1; fin_cases i; · exact h1
      · change g 1 = 0; linarith)

/-- The projected knots of `SimplexSpline.linearBSplineSimplex` are `0, 1, 2`. -/
theorem linearBSplineSimplex_projSlice (i : Fin 3) :
    projSlice 1 1 (linearBSplineSimplex.points i) 0 = (i : ℝ) := by
  fin_cases i <;> norm_num [linearBSplineSimplex]

/-- The `2`-dimensional area of `SimplexSpline.linearBSplineSimplex` equals `1`. -/
theorem volume_real_linearBSplineSimplex :
    volume.real linearBSplineSimplex.closedSimplex = 1 := by
  rw [volume_real_closedSimplex, linearMap_det_fin2]
  simp only [Affine.Simplex.coordLinear_single, one_smul, linearBSplineSimplex,
    Affine.Simplex.ofLinearIndependentSubZero_points, PiLp.sub_apply]
  norm_num

/-- **Example 1**: the volumetric simplex spline of `SimplexSpline.linearBSplineSimplex` agrees
pointwise everywhere on `ℝ` with the degree-`1` Cox–de Boor B-spline `BSpline.basis` on uniform
knots `0, 1, 2`. -/
theorem volSimplexSpline_linearBSplineSimplex (t : ℝ) :
    volSimplexSpline linearBSplineSimplex (toLp 2 ![t]) =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 1 0 t := by
  have hslice : sliceSet 1 1 linearBSplineSimplex.closedSimplex (toLp 2 ![t]) =
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 (min t (2 - t))} := by
    ext y; rw [mem_sliceSet_iff, Affine.Simplex.mem_closedSimplex_iff]; constructor
    · rintro ⟨α, hα0, hα1, hsum⟩
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) ↦ v (Fin.castAdd 1 0)) hsum
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) ↦ v (Fin.natAdd 1 0)) hsum
      rw [liftCoord_castAdd] at hc0; rw [liftCoord_natAdd] at hc1
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, linearBSplineSimplex,
        Affine.Simplex.ofLinearIndependentSubZero_points] at hc0 hc1 hα1
      have h0 := hα0 0; have h1 := hα0 1; have h2 := hα0 2; norm_num at hc0 hc1 hα1
      exact ⟨by linarith, le_min (by linarith) (by linarith)⟩
    · rintro ⟨hy0, hy_le⟩
      have hyt := hy_le.trans (min_le_left _ _); have hy2t := hy_le.trans (min_le_right _ _)
      refine ⟨![1 - (t + y 0) / 2, y 0, (t - y 0) / 2],
        fun i ↦ by fin_cases i <;> dsimp only <;> simp <;> linarith,
        by simp [Fin.sum_univ_succ]; ring, ?_⟩
      ext k; fin_cases k <;> dsimp only
      · rw [show (⟨0, by omega⟩ : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, liftCoord_castAdd]
        simp [Fin.sum_univ_succ, linearBSplineSimplex]
      · rw [show (⟨1, by omega⟩ : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, liftCoord_natAdd]
        simp [Fin.sum_univ_succ, linearBSplineSimplex]
  rw [volSimplexSpline_def, hslice, volume_real_fin1_Icc, volume_real_linearBSplineSimplex,
    div_one, sub_zero, BSpline.basis_succ_apply, BSpline.basis_zero_apply,
    BSpline.basis_zero_apply]
  norm_num
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [max_eq_left ((min_le_left _ _).trans ht0.le),
      ite_eq_right (not_and.mpr fun h _ ↦ not_le_of_gt ht0 h),
      ite_eq_right (not_and.mpr fun h _ ↦ by linarith)]; ring
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rw [min_eq_left (by linarith), max_eq_right ht0, ite_eq_left ⟨ht0, ht1⟩,
        ite_eq_right (not_and.mpr fun h _ ↦ by linarith)]; ring
    · rcases lt_or_ge t 2 with ht2 | ht2
      · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          ite_eq_right (not_and.mpr fun _ h ↦ by linarith), ite_eq_left ⟨ht1, ht2⟩]; ring
      · rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
          ite_eq_right (not_and.mpr fun _ h ↦ by linarith),
          ite_eq_right (not_and.mpr fun _ h ↦ by linarith)]; ring

/-! #### Example 2: Univariate quadratic B-spline on knots `0, 1, 2, 3` (`s = 1, d = 2`) -/

/-- Explicit `3`-simplex in `ℝ^3` with vertices `(0, 0, 0)`, `(1, 1, 0)`, `(2, 0, 1)`, `(3, 0, 0)`
projecting onto the univariate knots `0, 1, 2, 3`. -/
noncomputable def quadraticBSplineSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (1 + 2))) (1 + 2) :=
  Affine.Simplex.ofLinearIndependentSubZero
    (![toLp 2 ![0, 0, 0], toLp 2 ![1, 1, 0], toLp 2 ![2, 0, 1], toLp 2 ![3, 0, 0]] :
      Fin 4 → EuclideanSpace ℝ (Fin (1 + 2)))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
      norm_num at h0 h1 h2; fin_cases i; · exact h1
      · exact h2
      · change g 2 = 0; linarith)

/-- The projected knots of `SimplexSpline.quadraticBSplineSimplex` are `0, 1, 2, 3`. -/
theorem quadraticBSplineSimplex_projSlice (i : Fin 4) :
    projSlice 1 2 (quadraticBSplineSimplex.points i) 0 = (i : ℝ) := by
  fin_cases i <;> norm_num [quadraticBSplineSimplex]

/-- The `3`-dimensional volume of `SimplexSpline.quadraticBSplineSimplex` equals `1 / 2`. -/
theorem volume_real_quadraticBSplineSimplex :
    volume.real quadraticBSplineSimplex.closedSimplex = 1 / 2 := by
  rw [volume_real_closedSimplex, linearMap_det_fin3]
  simp only [Affine.Simplex.coordLinear_single, one_smul, quadraticBSplineSimplex,
    Affine.Simplex.ofLinearIndependentSubZero_points, PiLp.sub_apply]
  norm_num

private lemma sliceSet_quadraticBSplineSimplex (t : ℝ) :
    sliceSet 1 2 quadraticBSplineSimplex.closedSimplex (toLp 2 ![t]) =
      {y : EuclideanSpace ℝ (Fin 2) |
        0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 2 * y 1 ≤ t ∧ 2 * y 0 + y 1 ≤ 3 - t} := by
  ext y; rw [mem_sliceSet_iff, Affine.Simplex.mem_closedSimplex_iff]; constructor
  · rintro ⟨α, hα0, hα1, hsum⟩
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 2)) ↦ v (Fin.castAdd 2 0)) hsum
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 2)) ↦ v (Fin.natAdd 1 0)) hsum
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 2)) ↦ v (Fin.natAdd 1 1)) hsum
    rw [liftCoord_castAdd] at hc0; rw [liftCoord_natAdd] at hc1; rw [liftCoord_natAdd] at hc2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      quadraticBSplineSimplex,
      Affine.Simplex.ofLinearIndependentSubZero_points] at hc0 hc1 hc2 hα1
    have h0 := hα0 0; have h1 := hα0 1; have h2 := hα0 2; have h3 := hα0 3
    norm_num at hc0 hc1 hc2 hα1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hy0, hy1, hle1, hle2⟩
    refine ⟨![(3 - t - 2 * y 0 - y 1) / 3, y 0, y 1, (t - y 0 - 2 * y 1) / 3],
      fun i ↦ by fin_cases i <;> dsimp only <;> simp <;> linarith,
      by simp [Fin.sum_univ_succ]; ring, ?_⟩
    ext k; fin_cases k <;> dsimp only
    · rw [show (⟨0, by omega⟩ : Fin (1 + 2)) = Fin.castAdd 2 0 from rfl, liftCoord_castAdd]
      simp [Fin.sum_univ_succ, quadraticBSplineSimplex]; ring
    · rw [show (⟨1, by omega⟩ : Fin (1 + 2)) = Fin.natAdd 1 0 from rfl, liftCoord_natAdd]
      simp [Fin.sum_univ_succ, quadraticBSplineSimplex]
    · rw [show (⟨2, by omega⟩ : Fin (1 + 2)) = Fin.natAdd 1 1 from rfl, liftCoord_natAdd]
      simp [Fin.sum_univ_succ, quadraticBSplineSimplex]

private lemma volume_real_quadraticSlice_eq_integral (t : ℝ) :
    volume.real (sliceSet 1 2 quadraticBSplineSimplex.closedSimplex (toLp 2 ![t])) =
      ∫ u : ℝ, if 0 ≤ u then max 0 (min ((t - u) / 2) (3 - t - 2 * u)) else 0 := by
  let S := sliceSet 1 2 quadraticBSplineSimplex.closedSimplex (toLp 2 ![t])
  have hS_compact : IsCompact S :=
    (quadraticBSplineSimplex.isCompact_closedSimplex.image
      (projFiber 1 2).continuous).of_isClosed_subset
      (isClosed_sliceSet quadraticBSplineSimplex.isClosed_closedSimplex _)
      fun y hy ↦ ⟨liftCoord 1 2 (toLp 2 ![t]) y, hy, projFiber_liftCoord 1 2 _ y⟩
  have hvol : volume.real S = ∫ x : EuclideanSpace ℝ (Fin 1), volume.real (sliceSet 1 1 S x) := by
    simpa [setIntegral_const] using (integral_mul_volume_real_sliceSet (s := 1) (d := 1)
      hS_compact (f := fun _ ↦ (1 : ℝ)) continuous_const).symm
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  rw [hvol, ← he.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change volume.real (sliceSet 1 1 S x) =
    if 0 ≤ x 0 then max 0 (min ((t - x 0) / 2) (3 - t - 2 * x 0)) else 0
  have hl0 : ∀ y, liftCoord 1 1 x y 0 = x 0 := fun y ↦ liftCoord_castAdd 1 1 x y 0
  have hl1 : ∀ y, liftCoord 1 1 x y 1 = y 0 := fun y ↦ liftCoord_natAdd 1 1 x y 0
  by_cases hx0 : 0 ≤ x 0
  · rw [ite_eq_left hx0, show sliceSet 1 1 S x = {y : EuclideanSpace ℝ (Fin 1) |
        y 0 ∈ Set.Icc 0 (min ((t - x 0) / 2) (3 - t - 2 * x 0))} by
      ext y; simp only [mem_sliceSet_iff, S, sliceSet_quadraticBSplineSimplex, Set.mem_ofPred_eq,
        Set.mem_Icc, hl0 y, hl1 y]
      exact ⟨fun ⟨_, hy0, h1, h2⟩ ↦ ⟨hy0, le_min (by linarith) (by linarith)⟩,
        fun ⟨hy0, h⟩ ↦ ⟨hx0, hy0, by linarith [h.trans (min_le_left _ _)],
          by linarith [h.trans (min_le_right _ _)]⟩⟩,
      volume_real_fin1_Icc, sub_zero]
  · rw [ite_eq_right hx0, show sliceSet 1 1 S x = ∅ by
      ext y; simp only [mem_sliceSet_iff, S, sliceSet_quadraticBSplineSimplex, Set.mem_ofPred_eq,
        mem_empty_iff_false, iff_false, hl0 y]; exact fun h ↦ hx0 h.1]; simp

private lemma basis_quadratic_uniform (t : ℝ) :
    BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 2 0 t =
      if 0 ≤ t ∧ t < 1 then t ^ 2 / 2
      else if 1 ≤ t ∧ t < 2 then -t ^ 2 + 3 * t - 3 / 2
      else if 2 ≤ t ∧ t < 3 then (3 - t) ^ 2 / 2
      else 0 := by
  rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, BSpline.basis_succ_apply,
    BSpline.basis_zero_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]; norm_num
  rcases lt_or_ge t 0 with ht0 | ht0
  · simp [not_le.mpr ht0, show ¬ 1 ≤ t by linarith, show ¬ 2 ≤ t by linarith]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · simp [ht0, ht1, show ¬ 1 ≤ t by linarith, show ¬ 2 ≤ t by linarith]; ring
    · rcases lt_or_ge t 2 with ht2 | ht2
      · simp [ht1, ht2, show ¬ t < 1 by linarith, show ¬ 2 ≤ t by linarith]; ring
      · rcases lt_or_ge t 3 with ht3 | ht3
        · simp [ht2, ht3, show ¬ t < 1 by linarith, show ¬ t < 2 by linarith]; ring
        · simp [show ¬ t < 1 by linarith, show ¬ t < 2 by linarith, show ¬ t < 3 by linarith]

/-- **Example 2**: the volumetric simplex spline of `SimplexSpline.quadraticBSplineSimplex` agrees
pointwise everywhere on `ℝ` with the degree-`2` Cox–de Boor B-spline `BSpline.basis` on uniform
knots `0, 1, 2, 3`. -/
theorem volSimplexSpline_quadraticBSplineSimplex (t : ℝ) :
    volSimplexSpline quadraticBSplineSimplex (toLp 2 ![t]) =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 2 0 t := by
  rw [volSimplexSpline_def, volume_real_quadraticSlice_eq_integral,
    volume_real_quadraticBSplineSimplex, basis_quadratic_uniform]
  let f : ℝ → ℝ := fun u ↦ if 0 ≤ u then max 0 (min ((t - u) / 2) (3 - t - 2 * u)) else 0
  change (∫ u : ℝ, f u) / (1 / 2) = _
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hzero : ∀ u, f u = 0 := fun u ↦ by
      dsimp only [f]; split_ifs with hu
      · exact max_eq_left ((min_le_left _ _).trans (by linarith))
      · rfl
    simp [hzero, not_le.mpr ht0, show ¬ 1 ≤ t by linarith, show ¬ 2 ≤ t by linarith]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rw [integral_eq_affine_Icc (a := 0) (b := t) (c := -(1 / 2)) (d := t / 2) ht0
        (fun u hu ↦ by
          dsimp only [f]; split_ifs with hu0
          · exact max_eq_left ((min_le_left _ _).trans
              (by linarith [lt_of_not_ge fun hle ↦ hu ⟨hu0, hle⟩]))
          · rfl)
        (fun u hu ↦ by
          dsimp only [f]; rw [ite_eq_left hu.1, min_eq_left (by linarith [hu.2]),
            max_eq_right (by linarith [hu.2])]; ring),
        ite_eq_left ⟨ht0, ht1⟩]; ring
    · rcases lt_or_ge t 2 with ht2 | ht2
      · have h1 : ∀ u ∈ Set.Ioc 0 (2 - t), f u = -(1 / 2) * u + t / 2 := fun u hu ↦ by
          dsimp only [f]; rw [ite_eq_left hu.1.le, min_eq_left (by linarith [hu.2]),
            max_eq_right (by linarith [hu.2])]; ring
        have h2 : ∀ u ∈ Set.Ioc (2 - t) ((3 - t) / 2), f u = -2 * u + (3 - t) := fun u hu ↦ by
          dsimp only [f]; rw [ite_eq_left (by linarith [hu.1]), min_eq_right (by linarith [hu.1]),
            max_eq_right (by linarith [hu.2])]; ring
        have htot : ∫ u : ℝ, f u =
            (∫ u in Set.Icc 0 (2 - t), (-(1 / 2) * u + t / 2)) +
              ∫ u in Set.Icc (2 - t) ((3 - t) / 2), (-2 * u + (3 - t)) := by
          rw [integral_indicator_Icc_eq (a := 0) (b := (3 - t) / 2) (g := f)
            (fun u hu ↦ by
              dsimp only [f]; split_ifs with hu0
              · exact max_eq_left ((min_le_right _ _).trans
                  (by linarith [lt_of_not_ge fun hle ↦ hu ⟨hu0, hle⟩]))
              · rfl) (fun _ _ ↦ rfl),
            integral_Icc_eq_integral_Ioc,
            ← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ 2 - t) (by linarith),
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (integrableOn_Ioc_of_eq_affine h1) (integrableOn_Ioc_of_eq_affine h2),
            integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
            setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2]
        rw [htot, setIntegral_Icc_affine (by linarith), setIntegral_Icc_affine (by linarith),
          ite_eq_right (not_and.mpr fun _ h ↦ by linarith), ite_eq_left ⟨ht1, ht2⟩]; ring
      · rcases lt_or_ge t 3 with ht3 | ht3
        · rw [integral_eq_affine_Icc (a := 0) (b := (3 - t) / 2) (c := -2) (d := 3 - t)
            (by linarith)
            (fun u hu ↦ by
              dsimp only [f]; split_ifs with hu0
              · exact max_eq_left ((min_le_right _ _).trans
                  (by linarith [lt_of_not_ge fun hle ↦ hu ⟨hu0, hle⟩]))
              · rfl)
            (fun u hu ↦ by
              dsimp only [f]; rw [ite_eq_left hu.1, min_eq_right (by linarith [hu.1]),
                max_eq_right (by linarith [hu.2])]; ring),
            ite_eq_right (not_and.mpr fun _ h ↦ by linarith),
            ite_eq_right (not_and.mpr fun _ h ↦ by linarith), ite_eq_left ⟨ht2, ht3⟩]; ring
        · have hzero : ∀ u, f u = 0 := fun u ↦ by
            dsimp only [f]; split_ifs with hu
            · exact max_eq_left ((min_le_right _ _).trans (by linarith))
            · rfl
          simp [hzero, show ¬ t < 1 by linarith, show ¬ t < 2 by linarith,
            show ¬ t < 3 by linarith]

/-! #### Example 3: Bivariate piecewise-linear tent spline on 4 planar knots (`s = 2, d = 1`) -/

/-- Explicit `3`-simplex in `ℝ^3` with vertices `(0, 0, 0)`, `(3, 0, 0)`, `(0, 3, 0)`, `(1, 1, 1)`
projecting onto the `4` planar knots `(0, 0)`, `(3, 0)`, `(0, 3)`, `(1, 1)` in `ℝ^2`. -/
noncomputable def bivariateTentSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (2 + 1) :=
  Affine.Simplex.ofLinearIndependentSubZero
    (![toLp 2 ![0, 0, 0], toLp 2 ![3, 0, 0], toLp 2 ![0, 3, 0], toLp 2 ![1, 1, 1]] :
      Fin 4 → EuclideanSpace ℝ (Fin (2 + 1)))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
      norm_num at h0 h1 h2; fin_cases i; · change g 0 = 0; linarith
      · change g 1 = 0; linarith
      · exact h2)

/-- The `3`-dimensional volume of `SimplexSpline.bivariateTentSimplex` equals `3 / 2`. -/
theorem volume_real_bivariateTentSimplex :
    volume.real bivariateTentSimplex.closedSimplex = 3 / 2 := by
  rw [volume_real_closedSimplex, linearMap_det_fin3]
  simp only [Affine.Simplex.coordLinear_single, one_smul, bivariateTentSimplex,
    Affine.Simplex.ofLinearIndependentSubZero_points, PiLp.sub_apply]
  norm_num

/-- **Example 3**: the volumetric simplex spline of `SimplexSpline.bivariateTentSimplex` is the
explicit piecewise-linear bivariate tent function
`(2 / 3) * max 0 (min (x 0) (min (x 1) (3 - x 0 - x 1)))` supported on the triangle
`conv{(0, 0), (3, 0), (0, 3)}`. -/
theorem volSimplexSpline_bivariateTentSimplex (x : EuclideanSpace ℝ (Fin 2)) :
    volSimplexSpline bivariateTentSimplex x =
      (2 / 3) * max 0 (min (x 0) (min (x 1) (3 - x 0 - x 1))) := by
  have hslice : sliceSet 2 1 bivariateTentSimplex.closedSimplex x =
      {y : EuclideanSpace ℝ (Fin 1) |
        y 0 ∈ Set.Icc 0 (min (x 0) (min (x 1) (3 - x 0 - x 1)))} := by
    ext y; rw [mem_sliceSet_iff, Affine.Simplex.mem_closedSimplex_iff]; constructor
    · rintro ⟨α, hα0, hα1, hsum⟩
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) ↦ v (Fin.castAdd 1 0)) hsum
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) ↦ v (Fin.castAdd 1 1)) hsum
      have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) ↦ v (Fin.natAdd 2 0)) hsum
      rw [liftCoord_castAdd] at hc0; rw [liftCoord_castAdd] at hc1; rw [liftCoord_natAdd] at hc2
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, bivariateTentSimplex,
        Affine.Simplex.ofLinearIndependentSubZero_points] at hc0 hc1 hc2 hα1
      have h0 := hα0 0; have h1 := hα0 1; have h2 := hα0 2; have h3 := hα0 3
      norm_num at hc0 hc1 hc2 hα1
      exact ⟨by linarith, le_min (by linarith) (le_min (by linarith) (by linarith))⟩
    · rintro ⟨hy0, hyle⟩
      have h0 := hyle.trans (min_le_left _ _)
      have h1 := (hyle.trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (hyle.trans (min_le_right _ _)).trans (min_le_right _ _)
      refine ⟨![(3 - x 0 - x 1 - y 0) / 3, (x 0 - y 0) / 3, (x 1 - y 0) / 3, y 0],
        fun i ↦ by fin_cases i <;> dsimp only <;> simp <;> linarith,
        by simp [Fin.sum_univ_succ]; ring, ?_⟩
      ext k; fin_cases k <;> dsimp only
      · rw [show (⟨0, by omega⟩ : Fin (2 + 1)) = Fin.castAdd 1 0 from rfl, liftCoord_castAdd]
        simp [Fin.sum_univ_succ, bivariateTentSimplex]
      · rw [show (⟨1, by omega⟩ : Fin (2 + 1)) = Fin.castAdd 1 1 from rfl, liftCoord_castAdd]
        simp [Fin.sum_univ_succ, bivariateTentSimplex]
      · rw [show (⟨2, by omega⟩ : Fin (2 + 1)) = Fin.natAdd 2 0 from rfl, liftCoord_natAdd]
        simp [Fin.sum_univ_succ, bivariateTentSimplex]
  rw [volSimplexSpline_def, hslice, volume_real_fin1_Icc, volume_real_bivariateTentSimplex,
    sub_zero]; ring

/-- Positive peak witness in `ℝ^2`: `SimplexSpline.bivariateTentSimplex` achieves peak value
`2 / 3 > 0` at the interior knot `(1, 1)`. -/
theorem volSimplexSpline_bivariateTentSimplex_peak :
    volSimplexSpline bivariateTentSimplex (toLp 2 ![1, 1]) = 2 / 3 := by
  rw [volSimplexSpline_bivariateTentSimplex]; norm_num

/-- Exterior vanishing witness in `ℝ^2`: `SimplexSpline.bivariateTentSimplex` vanishes at
`(-1, 0)` outside the convex hull of its planar knots. -/
theorem volSimplexSpline_bivariateTentSimplex_outside :
    volSimplexSpline bivariateTentSimplex (toLp 2 ![-1, 0]) = 0 := by
  rw [volSimplexSpline_bivariateTentSimplex]; norm_num

end ConcreteExamples

end SimplexSpline

