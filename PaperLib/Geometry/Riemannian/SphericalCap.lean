/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryDivergence
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Hemisphere
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Pullback Spherical Caps, Outward Colatitude Normal, and Volume Bridges

This module constructs smooth pullback Riemannian spherical caps `SphericalCap d r` (`0 < r < 1`)
on the `(d + 1)`-dimensional closed unit ball via inverse stereographic projection from the South
Pole, computes their outward boundary unit normal vector field and boundary diffeomorphism onto
`S^d`, and establishes exact interior and boundary Riemannian volume laws.

## Main declarations (in `PaperLib.Geometry.Riemannian`)

* `equatorLinearIsometry`, `hemisphereMap`, `sphericalCapMap`, `sphericalCapMap_last_pos`,
  `isSmoothEmbedding_sphericalCapMap`: equatorial embedding `ℝ^{d+1} →ₗᵢ[ℝ] ℝ^{d+2}`, closed upper
  hemisphere map `closedBall 0 1 → S^{d+1}`, and `C^∞` smooth embedding `sphericalCapMap d r`
  (`0 < r < 1`) into `{q ∈ S^{d+1} | 0 < q (Fin.last (d + 1))}`.
* `sphericalCapMetric`, `SphericalCap`, `sphericalCapVal`, `range_sphericalCapVal`,
  `isLocalRiemannianIsometry_sphericalCapVal`, `laplaceBeltrami_comp_sphericalCapVal`: pullback
  Riemannian spherical cap manifold with boundary, exact spherical-cap image, local Riemannian
  isometry property, and Laplace--Beltrami intertwining.
* `colatitudeTangent`, `colatitudeVector`, `colatitudeVector_eq_sum_mgradient`,
  `colatitudeTangent_sphericalCapVal_boundary`, `mvfderiv_sphericalCapVal_unitOutwardNormal`,
  `mfderiv_sphericalCapVal_unitOutwardNormal`,
  `inner_mgradient_comp_sphericalCapVal_unitOutwardNormal`,
  `inner_mgradient_coe_colatitudeVector`,
  `inner_mgradient_sphericalCapVal_unitOutwardNormal`: ambient and intrinsic colatitude unit
  tangent vector, basis expansion, boundary formula, and outward normal derivative on
  `∂(SphericalCap d r)`.
* `boundarySphericalCapDiffeomorph`, `capBoundaryEmbed`,
  `inner_mfderiv_boundarySphericalCapDiffeomorph`, `integral_boundarySphericalCap_eq`,
  `map_sphericalCapVal_riemannianVolume`, `integral_comp_sphericalCapVal`:
  diffeomorphic identification `∂(SphericalCap d r) ≃ₘ^∞ S^d`, exact boundary volume scaling
  `(2 * r / (1 + r ^ 2)) ^ d • riemannianVolume (𝓡 d) S^d` for all `d : ℕ`, and interior
  Riemannian volume pushforward bridge.

## References

* John M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018.
  DOI: `10.1007/978-3-319-91755-9`.
* Isaac Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984.
  DOI: `10.1016/s0079-8169(08)x6051-9`.
-/

public section

noncomputable section

open Bundle EuclideanGeometry Filter Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Riemannian

open TauCeti.Manifold

local instance instFactFinrankSucc {n : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactFinrankAddTwo {n : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Section 1: Equatorial Isometry, Hemisphere Map, and Spherical Cap Embeddings -/

section HemisphereAndCapEmbeddings

/-- Canonical linear isometry embedding `ℝ^{d+1} →ₗᵢ[ℝ] ℝ^{d+2}` into the equatorial hyperplane
`{x | x (Fin.last (d + 1)) = 0}`. -/
def equatorLinearIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  LinearMap.isometryOfInner
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.lastCases (0 : ℝ) x.ofLp)
      map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, inner_zero_right, add_zero]

/-- Evaluation of `equatorLinearIsometry` on embedded coordinates `i.castSucc`. -/
@[simp]
theorem equatorLinearIsometry_apply_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin (d + 1)) : equatorLinearIsometry d x i.castSucc = x i := by
  simp [equatorLinearIsometry]

/-- Evaluation of `equatorLinearIsometry` on the polar coordinate `Fin.last (d + 1)`. -/
@[simp]
theorem equatorLinearIsometry_apply_last (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    equatorLinearIsometry d x (Fin.last (d + 1)) = 0 := by simp [equatorLinearIsometry]

/-- The North Pole unit basis vector `e_{d+1} = EuclideanSpace.single (Fin.last (d + 1)) 1` is
orthogonal to the range of `equatorLinearIsometry d`. -/
theorem inner_single_last_equatorLinearIsometry (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) (equatorLinearIsometry d x) = 0 := by
  rw [EuclideanSpace.inner_single_left]; simp

/-- Symmetry of orthogonality between `equatorLinearIsometry d x` and `e_{d+1}`. -/
theorem inner_equatorLinearIsometry_single_last (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℝ (equatorLinearIsometry d x) (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) = 0 := by
  rw [real_inner_comm, inner_single_last_equatorLinearIsometry]

private def southPoleSphere (d : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨-EuclideanSpace.single (Fin.last (d + 1)) 1, by simp⟩

private lemma inner_southPoleSphere_equatorLinearIsometry (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℝ (southPoleSphere d : EuclideanSpace ℝ (Fin (d + 2)))
      (equatorLinearIsometry d x) = 0 := by
  simp [southPoleSphere, inner_single_last_equatorLinearIsometry]

/-- Inverse stereographic parameterization of the closed upper hemisphere of `S^{d+1}` from the
South Pole `-e_{d+1}`, mapping `closedBall (0 : ℝ^{d+1}) 1` into `S^{d+1}` and sending the
boundary sphere `‖x‖ = 1` onto the equator `equatorLinearIsometry d`. -/
def hemisphereMap (d : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  (equatorLinearIsometry d).closedBallHemisphereMap (southPoleSphere d)
    (inner_southPoleSphere_equatorLinearIsometry d)

/-- Explicit ambient formula for `hemisphereMap d`:
`hemisphereMap d x = (1 + ‖x‖²)⁻¹ • (2 • equatorLinearIsometry d x + (1 - ‖x‖²) • e_{d+1})`. -/
@[simp]
theorem coe_hemisphereMap (d : ℕ) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (hemisphereMap d x : EuclideanSpace ℝ (Fin (d + 2))) =
      (1 + ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)⁻¹ •
        ((2 : ℝ) • equatorLinearIsometry d x +
          (1 - ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) •
            EuclideanSpace.single (Fin.last (d + 1)) 1) := by
  rw [hemisphereMap, LinearIsometry.coe_closedBallHemisphereMap_apply]
  simp only [southPoleSphere, smul_neg, ← neg_sub (1 : ℝ), neg_smul, neg_neg]

/-- On the boundary sphere `‖x‖ = 1`, `hemisphereMap d x` coincides in `ℝ^{d+2}` with
`equatorLinearIsometry d x`. -/
theorem coe_hemisphereMap_of_norm_eq_one (d : ℕ)
    {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1) :
    (hemisphereMap d x : EuclideanSpace ℝ (Fin (d + 2))) = equatorLinearIsometry d x :=
  (equatorLinearIsometry d).closedBallHemisphereMap_apply_of_norm_eq_one
    (inner_southPoleSphere_equatorLinearIsometry d) hx

/-- On the boundary sphere `‖x‖ = 1`, `hemisphereMap d x` equals
`⟨equatorLinearIsometry d x, _⟩`. -/
theorem hemisphereMap_of_norm_eq_one (d : ℕ)
    {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1) :
    hemisphereMap d x = ⟨equatorLinearIsometry d x, by simp [hx]⟩ :=
  Subtype.ext (coe_hemisphereMap_of_norm_eq_one d hx)

/-- `hemisphereMap d` is a `C^k` smooth embedding of manifolds with boundary for every `k : ℕ∞ω`. -/
theorem isSmoothEmbedding_hemisphereMap (d : ℕ) {k : ℕ∞ω} :
    IsSmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) k (hemisphereMap d) :=
  (equatorLinearIsometry d).isSmoothEmbedding_closedBallHemisphereMap
    (inner_southPoleSphere_equatorLinearIsometry d)

private def capAmbient (d : ℕ) (r : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  (1 + r ^ 2 * ‖z‖ ^ 2)⁻¹ • ((2 * r) • equatorLinearIsometry d z +
    (1 - r ^ 2 * ‖z‖ ^ 2) • EuclideanSpace.single (Fin.last (d + 1)) 1)

/-- Smooth spherical cap parameterization `x ↦ hemisphereMap d (r • x)` for `0 < r < 1`, mapping
the closed unit ball `closedBall (0 : ℝ^{d+1}) 1` into the open upper hemisphere of `S^{d+1}`. -/
def sphericalCapMap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  fun x ↦ hemisphereMap d ⟨r • (x : EuclideanSpace ℝ (Fin (d + 1))), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp x.2)).trans hr1.le⟩

/-- Explicit ambient formula for `sphericalCapMap d r`. -/
theorem coe_sphericalCapMap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphericalCapMap d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) =
      (1 + r ^ 2 * ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)⁻¹ •
        ((2 * r) • equatorLinearIsometry d x +
          (1 - r ^ 2 * ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) •
            EuclideanSpace.single (Fin.last (d + 1)) 1) := by
  rw [sphericalCapMap, coe_hemisphereMap,
    show ‖r • (x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      r ^ 2 * ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, mul_pow], map_smul, smul_smul]

/-- Last coordinate of `sphericalCapMap d r x` in `ℝ^{d+2}`. -/
@[simp]
theorem coe_sphericalCapMap_last (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphericalCapMap d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) =
      (1 - r ^ 2 * ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) /
        (1 + r ^ 2 * ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
  rw [coe_sphericalCapMap]; simp [inv_mul_eq_div]

/-- Every point in the image of `sphericalCapMap d r` (`0 < r < 1`) lies in the open upper
hemisphere `{q ∈ S^{d+1} | 0 < q (Fin.last (d + 1))}`. -/
theorem sphericalCapMap_last_pos (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 < (sphericalCapMap d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) := by
  rw [coe_sphericalCapMap_last]
  have hx2 : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin (d + 1))), mem_closedBall_zero_iff.mp x.2]
  exact div_pos (by nlinarith [sq_nonneg r, sq_nonneg ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖,
    show r ^ 2 < 1 by nlinarith]) (by positivity)

/-- On the boundary sphere `‖x‖ = 1`, `sphericalCapMap d r x` evaluates to
`(1 + r²)⁻¹ • ((2 r) • equatorLinearIsometry d x + (1 - r²) • e_{d+1})`. -/
theorem coe_sphericalCapMap_of_norm_eq_one (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1) :
    (sphericalCapMap d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) =
      (1 + r ^ 2)⁻¹ • ((2 * r) • equatorLinearIsometry d x +
        (1 - r ^ 2) • EuclideanSpace.single (Fin.last (d + 1)) 1) := by
  rw [coe_sphericalCapMap, hx, one_pow, mul_one]

section CapEmbeddingAux

private def capRescaledInversion (m : ℕ) [NeZero m] (c : ℝ) (hc : c ≠ 0) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) where
  toFun z := inversion (-EuclideanSpace.single (0 : Fin m) (1 : ℝ)) √2 (c⁻¹ • z)
  invFun y := c • inversion (-EuclideanSpace.single (0 : Fin m) (1 : ℝ)) √2 y
  source := {z | c⁻¹ • z ≠ -EuclideanSpace.single (0 : Fin m) (1 : ℝ)}
  target := {y | y ≠ -EuclideanSpace.single (0 : Fin m) (1 : ℝ)}
  map_source' _ hz := (inversion_eq_center (by positivity : (√2 : ℝ) ≠ 0)).not.2 hz
  map_target' _ hy := by
    simpa [smul_smul, hc] using (inversion_eq_center (by positivity : (√2 : ℝ) ≠ 0)).not.2 hy
  left_inv' _ _ := by simp [inversion_inversion _ (by positivity : (√2 : ℝ) ≠ 0), smul_smul, hc]
  right_inv' _ _ := by simp [inversion_inversion _ (by positivity : (√2 : ℝ) ≠ 0), smul_smul, hc]
  open_source := isOpen_ne_fun (continuous_const_smul _) continuous_const
  open_target := isOpen_ne_fun continuous_id continuous_const
  continuousOn_toFun := ContinuousOn.inversion continuousOn_const continuousOn_const
    (continuous_const_smul _).continuousOn fun _ hz ↦ hz
  continuousOn_invFun := (continuous_const_smul c).comp_continuousOn <|
    ContinuousOn.inversion continuousOn_const continuousOn_const continuousOn_id fun _ hy ↦ hy

private lemma contDiffOn_capRescaledInversion {m : ℕ} [NeZero m] (c : ℝ) (hc : c ≠ 0)
    {k : ℕ∞ω} :
    ContDiffOn ℝ k (capRescaledInversion m c hc) (capRescaledInversion m c hc).source :=
  fun _ hz ↦ (((contDiffAt_inversion hz).comp _
    (contDiff_const_smul _).contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).contDiffWithinAt

private lemma contDiffOn_capRescaledInversion_symm {m : ℕ} [NeZero m] (c : ℝ) (hc : c ≠ 0)
    {k : ℕ∞ω} :
    ContDiffOn ℝ k (capRescaledInversion m c hc).symm
      (capRescaledInversion m c hc).target :=
  fun _ hy ↦ (((contDiffAt_inversion hy).const_smul c).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).contDiffWithinAt

private def capConjRescaledInversion {m : ℕ} [NeZero m] (c : ℝ) (hc : c ≠ 0)
    {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Q : (EuclideanSpace ℝ (Fin m) × G) ≃L[ℝ] V) :
    OpenPartialHomeomorph V V :=
  Q.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    ((capRescaledInversion m c hc).prod (OpenPartialHomeomorph.refl G)) ≫ₕ
      Q.toHomeomorph.toOpenPartialHomeomorph

private lemma contDiffOn_capConjRescaledInversion_aux {m : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hf : ContDiffOn ℝ k f s)
    {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Q : (EuclideanSpace ℝ (Fin m) × G) ≃L[ℝ] V) :
    ContDiffOn ℝ k (fun z : V ↦ Q (f (Q.symm z).1, (Q.symm z).2))
      (Q.symm ⁻¹' (s ×ˢ univ)) :=
  Q.contDiff.comp_contDiffOn ((hf.comp (contDiff_fst.comp Q.symm.contDiff).contDiffOn
    fun _ (hz : _ ∈ Q.symm ⁻¹' (s ×ˢ univ)) ↦ hz.1).prodMk
    (contDiff_snd.comp Q.symm.contDiff).contDiffOn)

private def codRestrictSouthPoleOrthogonal (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ]
      (ℝ ∙ (southPoleSphere d : EuclideanSpace ℝ (Fin (d + 2))))ᗮ where
  toLinearMap := (equatorLinearIsometry d).toLinearMap.codRestrict _ fun x ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (inner_southPoleSphere_equatorLinearIsometry d x)
  norm_map' := (equatorLinearIsometry d).norm_map

end CapEmbeddingAux

/-- `sphericalCapMap d r` (`0 < r < 1`) is a `C^∞` smooth embedding of the manifold with boundary
`closedBall (0 : ℝ^{d+1}) 1` into the round sphere `sphere (0 : ℝ^{d+2}) 1`. -/
theorem isSmoothEmbedding_sphericalCapMap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    IsSmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ (sphericalCapMap d r hr0 hr1) := by
  have hemb : Topology.IsEmbedding (sphericalCapMap d r hr0 hr1) :=
    ((isSmoothEmbedding_hemisphereMap d (k := ∞)).isEmbedding.continuous.comp
      (Continuous.subtype_mk ((continuous_const_smul r).comp continuous_subtype_val) _)
      |>.isClosedEmbedding fun x y hxy ↦ Subtype.ext (smul_right_injective
        (EuclideanSpace ℝ (Fin (d + 1))) hr0.ne' (Subtype.ext_iff.mp
          ((isSmoothEmbedding_hemisphereMap d (k := ∞)).isEmbedding.injective hxy)))).isEmbedding
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_, hemb⟩
  obtain ⟨φ, hφx, -⟩ := TauCeti.exists_chartAt_closedBall_eq (n := d + 1) x
  let vPole := southPoleSphere d
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  let N : EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (d + 1)
      (ne_zero_of_mem_unit_sphere vPole)).repr.toLinearIsometry.comp
      ((codRestrictSouthPoleOrthogonal d).comp φ.symm.toLinearIsometry)
  let Q := N.prodOrthogonalRangeEquiv
  have h2r : (2 * r : ℝ) ≠ 0 := by positivity
  let ψ := stereographic' (d + 1) vPole ≫ₕ capConjRescaledInversion (2 * r) h2r Q
  have hcap_stereo : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∃ hmem : (2 * r) • equatorLinearIsometry d y.1 ∈
          (ℝ ∙ (vPole : EuclideanSpace ℝ (Fin (d + 2))))ᗮ,
        sphericalCapMap d r hr0 hr1 y =
          stereoInvFun (norm_eq_of_mem_sphere vPole) ⟨_, hmem⟩ := fun y ↦ by
    have hmem : (2 * r) • equatorLinearIsometry d y.1 ∈
        (ℝ ∙ (vPole : EuclideanSpace ℝ (Fin (d + 2))))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
        inner_southPoleSphere_equatorLinearIsometry, mul_zero]
    refine ⟨hmem, Subtype.ext ?_⟩
    rw [coe_sphericalCapMap, stereoInvFun_apply,
      show ‖(⟨(2 * r) • equatorLinearIsometry d y.1, hmem⟩ :
          (ℝ ∙ (vPole : EuclideanSpace ℝ (Fin (d + 2))))ᗮ)‖ =
          2 * r * ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ by
        rw [← Submodule.norm_coe, norm_smul, Real.norm_of_nonneg (by positivity),
          (equatorLinearIsometry d).norm_map]]
    simp only [vPole, southPoleSphere, smul_smul, smul_add, smul_neg, ← neg_smul]
    congr 1
    · congr 1; field_simp; ring
    · congr 1; field_simp; ring
  have hst : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      stereographic' (d + 1) vPole (sphericalCapMap d r hr0 hr1 y) =
        Q ((2 * r) • φ y.1, 0) := fun y ↦ by
    obtain ⟨hmem, h0⟩ := hcap_stereo y
    rw [LinearIsometry.prodOrthogonalRangeEquiv_apply_zero, map_smul]
    simp only [stereographic', OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph,
      show stereographic (norm_eq_of_mem_sphere vPole) (sphericalCapMap d r hr0 hr1 y) =
          ⟨(2 * r) • equatorLinearIsometry d y.1, hmem⟩ by
        rw [h0]; exact (stereographic (norm_eq_of_mem_sphere vPole)).right_inv (mem_univ _),
      N, LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply, ← LinearIsometryEquiv.map_smul]
    congr 1
  have hsrc : (capConjRescaledInversion (2 * r) h2r Q).source =
      Q.symm ⁻¹' ((capRescaledInversion (d + 1) (2 * r) h2r).source ×ˢ univ) := by
    ext z; simp [capConjRescaledInversion]
  have hsource : (TauCeti.closedBallChart φ).source ⊆
      sphericalCapMap d r hr0 hr1 ⁻¹' ψ.source := by
    intro y hy
    rw [TauCeti.closedBallChart_source, mem_ofPred_eq] at hy
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · obtain ⟨_, h0⟩ := hcap_stereo y
      rw [stereographic'_source, mem_compl_singleton_iff, h0]
      exact stereoInvFun_ne_north_pole _ _
    · rw [mem_preimage, hst, hsrc, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_prod]
      exact ⟨by rwa [capRescaledInversion, Set.mem_ofPred_eq, smul_smul,
        inv_mul_cancel₀ h2r, one_smul], mem_univ _⟩
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (d + 1)) ω
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := by
    refine TauCeti.trans_mem_maximalAtlas_of_contDiffAt
      (IsManifold.subset_maximalAtlas ⟨vPole, rfl⟩) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · exact ((contDiffOn_capConjRescaledInversion_aux (contDiffOn_capRescaledInversion (2 * r) h2r)
        Q).congr fun _ _ ↦ rfl).contDiffAt
        (hsrc ▸ (capConjRescaledInversion (2 * r) h2r Q).open_source.mem_nhds hz)
    · have htgt : (capConjRescaledInversion (2 * r) h2r Q).target =
          Q.symm ⁻¹' ((capRescaledInversion (d + 1) (2 * r) h2r).target ×ˢ univ) := by
        ext w; simp [capConjRescaledInversion]
      exact ((contDiffOn_capConjRescaledInversion_aux
        (contDiffOn_capRescaledInversion_symm (2 * r) h2r) Q).congr fun _ _ ↦ rfl).contDiffAt
        (htgt ▸ (capConjRescaledInversion (2 * r) h2r Q).open_target.mem_nhds hz)
  have hx : x ∈ (TauCeti.closedBallChart φ).source := by
    rwa [TauCeti.closedBallChart_source, mem_ofPred_eq]
  refine (IsImmersionAtOfComplement.mk_of_charts Q (TauCeti.closedBallChart φ) ψ hx
    (hsource hx) (IsManifold.maximalAtlas_subset_of_le le_top (IsManifold.subset_maximalAtlas
      (TauCeti.atlas_closedBall (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d + 1) ▸
        mem_range_self φ)))
    (IsManifold.maximalAtlas_subset_of_le le_top hψ) hsource fun u hu ↦ ?_).isImmersionAt
  rw [OpenPartialHomeomorph.extend_target', TauCeti.closedBallChart_target, image_univ,
    range_modelWithCornersEuclideanHalfSpace] at hu
  have hφ : φ ((TauCeti.closedBallChart φ).symm ((𝓡∂ (d + 1)).symm u)) =
      inversion (-e₀) √2 u := by
    rw [TauCeti.closedBallChart_symm_apply_coe, LinearIsometryEquiv.apply_symm_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le (hu : 0 ≤ u 0)]
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, id_eq, ψ,
    OpenPartialHomeomorph.coe_trans, hst, hφ, capConjRescaledInversion, capRescaledInversion,
    Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.coe_mk, ContinuousLinearEquiv.symm_apply_apply]
  rw [smul_smul, inv_mul_cancel₀ h2r, one_smul, inversion_inversion _ hsqrt2]

end HemisphereAndCapEmbeddings

/-! ### Section 2: Pullback Riemannian Spherical Cap and Outward Colatitude Normal -/

section PullbackSphericalCap

/-- Smooth pullback Riemannian metric on `closedBall (0 : ℝ^{d+1}) 1` induced by pulling back the
round sphere metric of `S^{d+1}` along `sphericalCapMap d r` (`0 < r < 1`). -/
def sphericalCapMetric (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x) :=
  ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).ofLE
    (le_top : (∞ : ℕ∞ω) ≤ ω)).pullback
    (sphericalCapMap d r hr0 hr1)
    ((isSmoothEmbedding_sphericalCapMap d r hr0 hr1).contMDiff :
      ContMDiff (𝓡∂ (d + 1)) (𝓡 (d + 1)) ((∞ : ℕ∞ω) + 1) (sphericalCapMap d r hr0 hr1))
    (fun x ↦ (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).isImmersion.mfderiv_injective
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)

/-- Evaluation of `sphericalCapMetric` on two tangent vectors as the round sphere inner product of
their pushforwards under `sphericalCapMap d r`. -/
@[simp]
theorem sphericalCapMetric_inner (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (v w : TangentSpace (𝓡∂ (d + 1)) x) :
    (sphericalCapMetric d r hr0 hr1).inner x v w =
      inner ℝ (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapMap d r hr0 hr1) x v)
        (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapMap d r hr0 hr1) x w) := by
  rw [sphericalCapMetric]
  convert ContMDiffRiemannianMetric.pullback_inner
    ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).ofLE
      (le_top : (∞ : ℕ∞ω) ≤ ω)) (sphericalCapMap d r hr0 hr1)
    (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).contMDiff
    (fun x ↦ (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).isImmersion.mfderiv_injective
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x) x v w using 1
  rw [ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- Compact smooth `(d + 1)`-dimensional spherical cap manifold with boundary, realized as
`closedBall (0 : ℝ^{d+1}) 1` endowed with the pullback round sphere metric `sphericalCapMetric`. -/
abbrev SphericalCap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :=
  TauCeti.WithMetric (sphericalCapMetric d r hr0 hr1)

instance instIsManifoldSphericalCap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℕ∞ω} : IsManifold (𝓡∂ (d + 1)) k (SphericalCap d r hr0 hr1) :=
  let _ : IsManifold (𝓡∂ (d + 1)) k
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := IsManifold.of_le (n := ω) le_top
  (WithMetric.homeomorph (sphericalCapMetric d r hr0 hr1)).pullback_isManifold (𝓡∂ (d + 1)) k

/-- `SphericalCap d r hr0 hr1` is Hausdorff (`T2Space`). -/
instance instT2SpaceSphericalCap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    T2Space (SphericalCap d r hr0 hr1) :=
  (WithMetric.homeomorph (sphericalCapMetric d r hr0 hr1)).isEmbedding.t2Space

/-- `SphericalCap d r hr0 hr1` is connected. -/
instance instConnectedSpaceSphericalCap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ConnectedSpace (SphericalCap d r hr0 hr1) := by
  have hconn : IsConnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    ⟨⟨0, by simp⟩, (convex_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).isPreconnected⟩
  have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isConnected_iff_connectedSpace.mp hconn
  exact (WithMetric.homeomorph (sphericalCapMetric d r hr0 hr1)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (sphericalCapMetric d r hr0 hr1)).symm.continuous

/-- `SphericalCap d r hr0 hr1` is second-countable. -/
instance instSecondCountableTopologySphericalCap (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    SecondCountableTopology (SphericalCap d r hr0 hr1) :=
  (WithMetric.homeomorph (sphericalCapMetric d r hr0 hr1)).isInducing.secondCountableTopology

/-- Canonical isometric embedding `SphericalCap d r hr0 hr1 → S^{d+1}` sending `x` to
`sphericalCapMap d r hr0 hr1 x.ofWithMetric`. -/
def sphericalCapVal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    SphericalCap d r hr0 hr1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  fun x ↦ sphericalCapMap d r hr0 hr1 x.ofWithMetric

/-- Evaluation of `sphericalCapVal` on `WithMetric.toWithMetric`. -/
@[simp]
theorem sphericalCapVal_toWithMetric (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalCapVal d r hr0 hr1 (WithMetric.toWithMetric (sphericalCapMetric d r hr0 hr1) x) =
      sphericalCapMap d r hr0 hr1 x := by simp [sphericalCapVal]

/-- `sphericalCapVal` is injective. -/
theorem sphericalCapVal_injective (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Function.Injective (sphericalCapVal d r hr0 hr1) :=
  (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).isEmbedding.injective.comp
    WithMetric.ofWithMetric_injective

/-- A point of `SphericalCap d r` lies on the manifold boundary `(𝓡∂ (d + 1)).boundary` if and
only if its underlying Euclidean coordinate has norm `1`. -/
@[simp]
theorem mem_boundary_sphericalCap_iff (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : SphericalCap d r hr0 hr1) :
    x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1) ↔
      ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by
  have hb : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1) ↔
      (𝓡∂ (d + 1)).IsBoundaryPoint x.ofWithMetric := by
    simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      WithMetric.extChartAt_apply]
  rw [hb, isBoundaryPoint_closedBall_iff]

/-- Every point of `SphericalCap d r` (`0 < r < 1`) maps into the open upper hemisphere
`{q ∈ S^{d+1} | 0 < q (Fin.last (d + 1))}`. -/
theorem sphericalCapVal_last_pos (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : SphericalCap d r hr0 hr1) :
    0 < (sphericalCapVal d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) :=
  sphericalCapMap_last_pos d r hr0 hr1 x.ofWithMetric

/-- Exact image of `sphericalCapVal d r hr0 hr1`: the closed spherical cap
`{q ∈ S^{d+1} | (1 - r²) / (1 + r²) ≤ q_{d+1}}`. -/
theorem range_sphericalCapVal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Set.range (sphericalCapVal d r hr0 hr1) =
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        (1 - r ^ 2) / (1 + r ^ 2) ≤
          (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, sphericalCapVal, coe_sphericalCapMap_last]
    have hx2 : ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))),
        mem_closedBall_zero_iff.mp x.ofWithMetric.2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r]
  · intro hq
    rw [Set.mem_ofPred_eq] at hq
    set qL : ℝ := (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))
    have hqL_pos : 0 < qL :=
      lt_of_lt_of_le (div_pos (by nlinarith [sq_nonneg r]) (by positivity)) hq
    have h1qL : 0 < 1 + qL := by linarith
    have hq_sq : (∑ i : Fin (d + 1),
        ((q : EuclideanSpace ℝ (Fin (d + 2))) i.castSucc) ^ 2) + qL ^ 2 = 1 := by
      have h1 : ‖(q : EuclideanSpace ℝ (Fin (d + 2)))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    let y : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun i : Fin (d + 1) ↦
      (q : EuclideanSpace ℝ (Fin (d + 2))) i.castSucc / (r * (1 + qL))
    have hy_sq : ‖y‖ ^ 2 = (1 - qL) / (r ^ 2 * (1 + qL)) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [y, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div,
        show ∑ i : Fin (d + 1), ((q : EuclideanSpace ℝ (Fin (d + 2))) i.castSucc) ^ 2 =
          1 - qL ^ 2 by linarith]
      field_simp [hr0.ne', h1qL.ne']; ring
    have hy_le_sq : ‖y‖ ^ 2 ≤ 1 := by
      rw [hy_sq, div_le_one (by positivity)]
      have hcross : 1 - r ^ 2 ≤ qL * (1 + r ^ 2) :=
        (div_le_iff₀ (by positivity : 0 < 1 + r ^ 2)).mp hq
      linarith
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg y]
    refine ⟨WithMetric.toWithMetric (sphericalCapMetric d r hr0 hr1) ⟨y, hy_mem⟩, Subtype.ext ?_⟩
    rw [sphericalCapVal_toWithMetric, coe_sphericalCapMap]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [PiLp.smul_apply, PiLp.add_apply,
        equatorLinearIsometry_apply_last, smul_eq_mul, PiLp.single_apply, ite_true,
        mul_zero, mul_one, zero_add, hy_sq]
      change (1 + r ^ 2 * ((1 - qL) / (r ^ 2 * (1 + qL))))⁻¹ *
          (1 - r ^ 2 * ((1 - qL) / (r ^ 2 * (1 + qL)))) = qL
      field_simp [hr0.ne', h1qL.ne']; ring
    · simp only [PiLp.smul_apply, PiLp.add_apply,
        equatorLinearIsometry_apply_castSucc, smul_eq_mul, PiLp.single_apply, Fin.castSucc_ne_last,
        ite_false, mul_zero, add_zero, hy_sq]
      dsimp only [y]
      field_simp [hr0.ne', h1qL.ne']; ring

/-- `sphericalCapVal` is `C^∞`-smooth. -/
theorem contMDiff_sphericalCapVal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ContMDiff (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ (sphericalCapVal d r hr0 hr1) :=
  (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).contMDiff.comp WithMetric.contMDiff_ofWithMetric

/-- `sphericalCapVal d r hr0 hr1` is a `C^∞` local Riemannian isometry from `SphericalCap d r`
into the round sphere `sphere (0 : ℝ^{d+2}) 1`. -/
theorem isLocalRiemannianIsometry_sphericalCapVal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.IsLocalRiemannianIsometry (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) where
  contMDiff := contMDiff_sphericalCapVal d r hr0 hr1
  isInvertible_mfderiv x := by
    have hinf : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    have hcomp : mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x =
        (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapMap d r hr0 hr1) x.ofWithMetric).comp
          (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric x) :=
      mfderiv_comp x ((isSmoothEmbedding_sphericalCapMap d r hr0 hr1).contMDiff.mdifferentiable
        hinf x.ofWithMetric) (WithMetric.contMDiff_ofWithMetric.mdifferentiable hinf x)
    have hinj := (isSmoothEmbedding_sphericalCapMap d r hr0 hr1).isImmersion.mfderiv_injective
      hinf x.ofWithMetric
    have hinj' : Function.Injective
        (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x) := by
      rw [hcomp, WithMetric.mfderiv_ofWithMetric]; exact hinj.comp (fun _ _ h ↦ h)
    have hdim : Module.finrank ℝ (TangentSpace (𝓡∂ (d + 1)) x) =
        Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1 x)) :=
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)).trans
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)).symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj' hdim).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v ↦
        LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq _ hinj' hdim) v⟩
  inner_mfderiv x v w := by
    have hinf : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    rw [show sphericalCapVal d r hr0 hr1 =
        sphericalCapMap d r hr0 hr1 ∘ WithMetric.ofWithMetric from rfl]
    have hcomp : ∀ u : TangentSpace (𝓡∂ (d + 1)) x,
        mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1))
            (sphericalCapMap d r hr0 hr1 ∘ WithMetric.ofWithMetric) x u =
          mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapMap d r hr0 hr1) x.ofWithMetric
            (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric x u) := fun u ↦ by
      rw [mfderiv_comp x ((isSmoothEmbedding_sphericalCapMap d r hr0 hr1).contMDiff.mdifferentiable
        hinf x.ofWithMetric) (WithMetric.contMDiff_ofWithMetric.mdifferentiable hinf x),
        ContinuousLinearMap.comp_apply]
    rw [WithMetric.inner_def, sphericalCapMetric_inner, hcomp v, hcomp w]

/-- On `SphericalCap d r`, the Laplace--Beltrami operator of `φ ∘ sphericalCapVal d r hr0 hr1`
agrees pointwise with the round-sphere Laplace--Beltrami operator of `φ`. -/
theorem laplaceBeltrami_comp_sphericalCapVal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ} {x : SphericalCap d r hr0 hr1}
    (hφ : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 φ (sphericalCapVal d r hr0 hr1 x)) :
    Manifold.laplaceBeltrami (𝓡∂ (d + 1)) (φ ∘ sphericalCapVal d r hr0 hr1) x =
      Manifold.laplaceBeltrami (𝓡 (d + 1)) φ (sphericalCapVal d r hr0 hr1 x) :=
  (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).laplaceBeltrami_comp hφ

/-- Ambient southward colatitude unit tangent vector at `q ∈ S^{d+1}`:
`colatitudeTangent d q = (1 / √(1 - q_{d+1}²)) • (q_{d+1} • q - e_{d+1})`. -/
def colatitudeTangent (d : ℕ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  (1 / Real.sqrt (1 - ((q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)) •
    (((q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) •
        (q : EuclideanSpace ℝ (Fin (d + 2))) - EuclideanSpace.single (Fin.last (d + 1)) 1)

/-- For every `q ∈ S^{d+1}`, `colatitudeTangent d q` is orthogonal to `q` in `ℝ^{d+2}`. -/
@[simp]
theorem inner_coe_colatitudeTangent (d : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    inner ℝ (q : EuclideanSpace ℝ (Fin (d + 2))) (colatitudeTangent d q) = 0 := by
  have hq : inner ℝ (q : EuclideanSpace ℝ (Fin (d + 2)))
      (q : EuclideanSpace ℝ (Fin (d + 2))) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.2, one_pow]
  rw [colatitudeTangent, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hq,
    EuclideanSpace.inner_single_right]
  simp

/-- Intrinsic southward colatitude tangent vector at `q ∈ S^{d+1}` corresponding to
`colatitudeTangent d q`. -/
def colatitudeVector (d : ℕ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    TangentSpace (𝓡 (d + 1)) q :=
  (TauCeti.sphereTangentEquiv q).symm ⟨colatitudeTangent d q,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_coe_colatitudeTangent d q)⟩

/-- Basis decomposition of `colatitudeVector d q` in terms of coordinate gradients of any
orthonormal basis `b` of `ℝ^{d+2}`. -/
theorem colatitudeVector_eq_sum_mgradient (d : ℕ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (d + 2))))
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    colatitudeVector d q =
      ∑ j : ι, inner ℝ (b j) (colatitudeTangent d q) •
        Manifold.mgradient (𝓡 (d + 1))
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
            inner ℝ (b j) (y : EuclideanSpace ℝ (Fin (d + 2)))) q := by
  rw [colatitudeVector, TauCeti.sphereTangentEquiv_symm_eq_sum_mgradient (n := d + 1) b]

/-- Pushforward of `colatitudeVector d q` under `Subtype.val : S^{d+1} → ℝ^{d+2}` equals
`colatitudeTangent d q`. -/
theorem mvfderiv_coe_colatitudeVector (d : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    mvfderiv (𝓡 (d + 1))
        (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2)))
        q (colatitudeVector d q) =
      colatitudeTangent d q := by
  rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv, colatitudeVector,
    LinearIsometryEquiv.apply_symm_apply]

/-- At an equatorial point `q = ⟨equatorLinearIsometry d y, _⟩`, `colatitudeTangent d q` equals
`-EuclideanSpace.single (Fin.last (d + 1)) 1`. -/
@[simp]
theorem colatitudeTangent_equator (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1)))
    (hy : equatorLinearIsometry d y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    colatitudeTangent d ⟨equatorLinearIsometry d y, hy⟩ =
      -EuclideanSpace.single (Fin.last (d + 1)) 1 := by simp [colatitudeTangent]

/-- Explicit ambient evaluation of `colatitudeTangent` at a boundary point of `SphericalCap d r`. -/
theorem colatitudeTangent_sphericalCapVal_boundary (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {x : SphericalCap d r hr0 hr1} (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) :
    colatitudeTangent d (sphericalCapVal d r hr0 hr1 x) =
      (1 + r ^ 2)⁻¹ • ((1 - r ^ 2) • equatorLinearIsometry d x.ofWithMetric -
        (2 * r) • EuclideanSpace.single (Fin.last (d + 1)) 1) := by
  set q := sphericalCapVal d r hr0 hr1 x
  have hq : (q : EuclideanSpace ℝ (Fin (d + 2))) = (1 + r ^ 2)⁻¹ •
      ((2 * r) • equatorLinearIsometry d x.ofWithMetric +
        (1 - r ^ 2) • EuclideanSpace.single (Fin.last (d + 1)) 1) :=
    coe_sphericalCapMap_of_norm_eq_one d r hr0 hr1
      ((mem_boundary_sphericalCap_iff d r hr0 hr1 x).mp hx)
  have hqlast : (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) =
      (1 - r ^ 2) / (1 + r ^ 2) := by rw [hq]; simp; ring
  have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (1 - ((q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2) =
      2 * r / (1 + r ^ 2) := by
    rw [hqlast, show 1 - ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 = (2 * r / (1 + r ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  rw [colatitudeTangent, hsqrt, hqlast, hq]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; field_simp; ring

private lemma norm_colatitudeTangent_sphericalCapVal_boundary (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) {x : SphericalCap d r hr0 hr1}
    (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) :
    ‖colatitudeTangent d (sphericalCapVal d r hr0 hr1 x)‖ = 1 := by
  rw [colatitudeTangent_sphericalCapVal_boundary d r hr0 hr1 hx]
  have hsq : ‖(1 - r ^ 2) • equatorLinearIsometry d x.ofWithMetric -
      (2 * r) • EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)‖ ^ 2 = (1 + r ^ 2) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, (equatorLinearIsometry d).norm_map,
      (mem_boundary_sphericalCap_iff d r hr0 hr1 x).mp hx, mul_one, sq_abs, norm_smul,
      Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs, real_inner_smul_left,
      real_inner_smul_right, inner_equatorLinearIsometry_single_last]; ring
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖(1 - r ^ 2) • equatorLinearIsometry d x.ofWithMetric -
        (2 * r) • EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)‖ = 1 + r ^ 2 by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)],
    inv_mul_cancel₀ (by positivity)]

private lemma fderiv_capAmbient_apply_self (d : ℕ) (r : ℝ)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1) :
    fderiv ℝ (capAmbient d r) u u = (2 * r / (1 + r ^ 2)) •
      ((1 + r ^ 2)⁻¹ • ((1 - r ^ 2) • equatorLinearIsometry d u -
        (2 * r) • EuclideanSpace.single (Fin.last (d + 1)) 1)) := by
  let eLast : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) 1
  let s : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ r ^ 2 * ‖z‖ ^ 2
  have hs_diff : DifferentiableAt ℝ s u :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero u).const_mul (r ^ 2)
  have hs_deriv : fderiv ℝ s u u = 2 * r ^ 2 := by
    have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ u) u := by
      simpa [fderiv_norm_sq_apply, two_smul] using
        ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero u).hasFDerivAt
    rw [show s = fun z ↦ r ^ 2 * ‖z‖ ^ 2 from rfl, fderiv_const_mul hnsq.differentiableAt,
      hnsq.fderiv]; simp [hu]; ring
  have hg₁_at : HasFDerivAt (fun z ↦ (1 + s z)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-((1 + s u) ^ 2)⁻¹) ∘SL fderiv ℝ s u) u :=
    (hasFDerivAt_inv (by dsimp only [s]; rw [hu]; positivity)).comp u
      (hs_diff.hasFDerivAt.const_add 1)
  have hg₂_at : HasFDerivAt
      (fun z ↦ (2 * r) • equatorLinearIsometry d z + (1 - s z) • eLast)
      ((2 * r) • (equatorLinearIsometry d).toContinuousLinearMap +
        (-fderiv ℝ s u).smulRight eLast) u :=
    ((2 * r) • (equatorLinearIsometry d).toContinuousLinearMap).hasFDerivAt.add
      (by simpa [sub_eq_add_neg] using
        ((hasFDerivAt_const (1 : ℝ) u).sub hs_diff.hasFDerivAt).smul_const eLast)
  rw [show capAmbient d r =
      (fun z ↦ (1 + s z)⁻¹) • (fun z ↦ (2 * r) • equatorLinearIsometry d z + (1 - s z) • eLast)
      from rfl, (hg₁_at.smul hg₂_at).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    LinearIsometry.coe_toContinuousLinearMap, eLast, s, hu, one_pow, mul_one, hs_deriv]
  have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; field_simp; ring

private lemma mvfderiv_coe_sphericalCapVal_boundary (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (y : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))) (v : TangentSpace (𝓡 d) y) :
    mvfderiv (𝓡 (d + 1)) (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2)))
        (sphericalCapVal d r hr0 hr1 y.1)
        (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) y.1
          (mfderiv (𝓡 d) (𝓡∂ (d + 1)) Subtype.val y v)) =
      mvfderiv (𝓡 d) ((Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2))) ∘
          sphericalCapVal d r hr0 hr1 ∘ Subtype.val) y v := by
  have hinc_md : MDifferentiableAt (𝓡 d) (𝓡∂ (d + 1))
      (Subtype.val : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) →
        SphericalCap d r hr0 hr1) y :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := d) (k := ∞)
      (SphericalCap d r hr0 hr1)).contMDiff.mdifferentiable (by simp)) y
  have hcap_md : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) y.1 :=
    (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).mdifferentiableAt y.1
  have hcoe_md : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 →
        EuclideanSpace ℝ (Fin (d + 2))) (sphericalCapVal d r hr0 hr1 y.1) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  rw [show mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) y.1
      (mfderiv (𝓡 d) (𝓡∂ (d + 1)) Subtype.val y v) =
      mfderiv (𝓡 d) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1 ∘ Subtype.val) y v from by
    rw [mfderiv_comp y hcap_md hinc_md, ContinuousLinearMap.comp_apply]]
  exact (mvfderiv_comp_apply y hcoe_md (hcap_md.comp y hinc_md) v).symm

/-- At every boundary point `x ∈ ∂(SphericalCap d r)`, the pushforward of `unitOutwardNormal hx`
to `ℝ^{d+2}` under `sphericalCapVal d r` equals `colatitudeTangent d (sphericalCapVal d r x)`. -/
theorem mvfderiv_sphericalCapVal_unitOutwardNormal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {x : SphericalCap d r hr0 hr1} (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) :
    mvfderiv (𝓡∂ (d + 1)) (Subtype.val ∘ sphericalCapVal d r hr0 hr1) x (unitOutwardNormal hx) =
      colatitudeTangent d (sphericalCapVal d r hr0 hr1 x) := by
  have hxnorm : ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    (mem_boundary_sphericalCap_iff d r hr0 hr1 x).mp hx
  set c : ℝ := 2 * r / (1 + r ^ 2)
  have hc_pos : 0 < c := by positivity
  let w_rad : TangentSpace (𝓡∂ (d + 1)) x.ofWithMetric :=
    (TauCeti.subtypeValClosedBallTangentEquiv (n := d + 1) x.ofWithMetric).symm
      (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))
  let ν : TangentSpace (𝓡∂ (d + 1)) x := (c⁻¹ • w_rad : EuclideanSpace ℝ (Fin (d + 1)))
  have hν_of : mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric x ν = c⁻¹ • w_rad :=
    WithMetric.mfderiv_ofWithMetric_apply x ν
  let ι_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) := Subtype.val
  let ι_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 →
      EuclideanSpace ℝ (Fin (d + 2)) := Subtype.val
  have hF_diff : DifferentiableAt ℝ (capAmbient d r) ((ι_ball ∘ WithMetric.ofWithMetric) x) := by
    have hnsq := (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
      (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))
    exact ((hnsq.const_mul (r ^ 2)).const_add 1 |>.inv (by positivity)).smul
      (((2 * r) • (equatorLinearIsometry d).toContinuousLinearMap).differentiableAt.add
        ((differentiableAt_const 1 |>.sub (hnsq.const_mul (r ^ 2))).smul_const _))
  have hw_rad_val : mvfderiv (𝓡∂ (d + 1)) ι_ball x.ofWithMetric w_rad =
      (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))) := by
    have he := ContinuousLinearMap.ext_iff.mp
      (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap
        (n := d + 1) x.ofWithMetric) w_rad
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at he
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact he.symm.trans
      ((TauCeti.subtypeValClosedBallTangentEquiv (n := d + 1) x.ofWithMetric).apply_symm_apply _)
  have hν_val : mvfderiv (𝓡∂ (d + 1)) (ι_sph ∘ sphericalCapVal d r hr0 hr1) x ν =
      colatitudeTangent d (sphericalCapVal d r hr0 hr1 x) := by
    have hsub_md : MDifferentiableAt (𝓡∂ (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        (ι_ball ∘ WithMetric.ofWithMetric) x :=
      (contMDiff_subtypeVal_closedBall.comp WithMetric.contMDiff_ofWithMetric).mdifferentiable
        one_ne_zero x
    rw [show (ι_sph ∘ sphericalCapVal d r hr0 hr1) =
        capAmbient d r ∘ ι_ball ∘ WithMetric.ofWithMetric from
        funext fun y ↦ coe_sphericalCapMap d r hr0 hr1 y.ofWithMetric,
      mvfderiv_comp_apply_of_differentiableAt hF_diff hsub_md ν,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, hν_of, map_smul, hw_rad_val, map_smul]
    change c⁻¹ • fderiv ℝ (capAmbient d r) (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))
        (x.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))) = _
    rw [fderiv_capAmbient_apply_self d r hxnorm,
      colatitudeTangent_sphericalCapVal_boundary d r hr0 hr1 hx, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hcap_md : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x :=
    (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).mdifferentiableAt x
  have hcoe_md : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      ι_sph (sphericalCapVal d r hr0 hr1 x) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have hν_unit : ‖ν‖ = 1 := by
    have hisom := (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).inner_mfderiv x ν ν
    have hsph := inner_tangentSpace_sphere (sphericalCapVal d r hr0 hr1 x)
      (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x ν)
      (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x ν)
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hisom, hsph,
        (mvfderiv_comp_apply x hcoe_md hcap_md ν).symm, hν_val, real_inner_self_eq_norm_sq,
        norm_colatitudeTangent_sphericalCapVal_boundary d r hr0 hr1 hx, one_pow]
    nlinarith [norm_nonneg ν]
  have hν_out : TauCeti.IsOutwardPointing x ν := by
    have hx' : x.ofWithMetric ∈ (𝓡∂ (d + 1)).boundary
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
      simpa only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
        ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply] using hx
    have hsmul := (TauCeti.isOutwardPointing_closedBall_radial (n := d) x.ofWithMetric hx').smul_pos
      (inv_pos.mpr hc_pos)
    have hcomp_eq : (extChartAt (𝓡∂ (d + 1)) x :
        SphericalCap d r hr0 hr1 → EuclideanSpace ℝ (Fin (d + 1))) =
        (extChartAt (𝓡∂ (d + 1)) x.ofWithMetric :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) ∘ WithMetric.ofWithMetric :=
      funext (WithMetric.extChartAt_apply x)
    have hmd1 : MDifferentiableAt (𝓡∂ (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        (extChartAt (𝓡∂ (d + 1)) x.ofWithMetric :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) x.ofWithMetric :=
      ((contMDiffOn_extChartAt (I := 𝓡∂ (d + 1)) (n := 1) (x := x.ofWithMetric)).contMDiffAt
        ((chartAt (EuclideanHalfSpace (d + 1)) x.ofWithMetric).open_source.mem_nhds
          (mem_chart_source _ _))).mdifferentiableAt one_ne_zero
    have hmd2 : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡∂ (d + 1))
        (WithMetric.ofWithMetric (g := sphericalCapMetric d r hr0 hr1)) x :=
      (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiable one_ne_zero x
    rw [TauCeti.isOutwardPointing_iff, and_iff_right hx, hcomp_eq, mfderiv_comp x hmd1 hmd2,
      ContinuousLinearMap.comp_apply, hν_of]
    exact (TauCeti.isOutwardPointing_iff.mp hsmul).2
  have hν_orth : ∀ v : TangentSpace (𝓡 d)
      (⟨x, hx⟩ : (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)),
      inner ℝ ν (mfderiv (𝓡 d) (𝓡∂ (d + 1))
        (Subtype.val : (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1) →
          SphericalCap d r hr0 hr1) ⟨x, hx⟩ v) = 0 := by
    intro v
    let ι_bd : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) → SphericalCap d r hr0 hr1 :=
      Subtype.val
    let bx : (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1) := ⟨x, hx⟩
    let u_tan := mfderiv (𝓡 d) (𝓡∂ (d + 1)) ι_bd bx v
    have hisom := (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).inner_mfderiv x ν u_tan
    have hsph := inner_tangentSpace_sphere (sphericalCapVal d r hr0 hr1 x)
      (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x ν)
      (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x u_tan)
    let w := mvfderiv (𝓡 (d + 1)) ι_sph (sphericalCapVal d r hr0 hr1 x)
      (mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x u_tan)
    have hw_orth_q :
        inner ℝ (sphericalCapVal d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2))) w = 0 :=
      inner_coe_mvfderiv_subtypeVal_sphere (sphericalCapVal d r hr0 hr1 x) _
    have hinc_md : MDifferentiableAt (𝓡 d) (𝓡∂ (d + 1)) ι_bd bx :=
      ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := d) (k := ∞)
        (SphericalCap d r hr0 hr1)).contMDiff.mdifferentiable (by simp)) bx
    have hw_eq : w = mvfderiv (𝓡 d) ((ι_sph ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) bx v :=
      mvfderiv_coe_sphericalCapVal_boundary d r hr0 hr1 bx v
    have hconst : (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
        inner ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) z) ∘
        ((ι_sph ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) =
        fun (_ : (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) ↦
          (1 - r ^ 2) / (1 + r ^ 2) := by
      funext y
      simp only [Function.comp_apply, ι_sph, ι_bd, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_one, one_mul]
      change (sphericalCapVal d r hr0 hr1 y.1 : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.last (d + 1)) = (1 - r ^ 2) / (1 + r ^ 2)
      rw [sphericalCapVal, coe_sphericalCapMap_last,
        (mem_boundary_sphericalCap_iff d r hr0 hr1 y.1).mp y.2, one_pow, mul_one]
    have hproj := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (φ := fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
        inner ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) z)
      (innerSL ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ))).differentiableAt
      ((hcoe_md.comp x hcap_md).comp bx hinc_md) v
    rw [hconst, mvfderiv_const, zero_apply] at hproj
    dsimp only [Function.comp_apply] at hproj
    have hinner_fd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
        inner ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) z)
        (ι_sph (sphericalCapVal d r hr0 hr1 (ι_bd bx))) =
        innerSL ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) :=
      (innerSL ℝ (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ))).hasFDerivAt.fderiv
    rw [hinner_fd, innerSL_apply_apply, ← hw_eq] at hproj
    rw [← hisom, hsph, (mvfderiv_comp_apply x hcoe_md hcap_md ν).symm, hν_val]
    change inner ℝ (colatitudeTangent d (sphericalCapVal d r hr0 hr1 x)) w = 0
    rw [colatitudeTangent, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      hw_orth_q, ← hproj, mul_zero, sub_zero, mul_zero]
  rw [← eq_unitOutwardNormal_of_isUnitOutwardNormal hx
    ((isUnitOutwardNormal_iff hx ν).mpr ⟨hν_unit, hν_out, hν_orth⟩), hν_val]

/-- At every boundary point `x ∈ ∂(SphericalCap d r)`, the intrinsic pushforward of
`unitOutwardNormal hx` to `T_{sphericalCapVal d r x} S^{d+1}` equals
`colatitudeVector d (sphericalCapVal d r x)`. -/
theorem mfderiv_sphericalCapVal_unitOutwardNormal (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {x : SphericalCap d r hr0 hr1} (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) :
    mfderiv (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x (unitOutwardNormal hx) =
      colatitudeVector d (sphericalCapVal d r hr0 hr1 x) := by
  apply (TauCeti.sphereTangentEquiv (sphericalCapVal d r hr0 hr1 x)).injective
  apply Subtype.ext
  have hcap_md : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x :=
    (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).mdifferentiableAt x
  have hcoe_md : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2)))
      (sphericalCapVal d r hr0 hr1 x) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  rw [← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    ← mvfderiv_comp_apply x hcoe_md hcap_md,
    mvfderiv_sphericalCapVal_unitOutwardNormal d r hr0 hr1 hx,
    ← mvfderiv_coe_colatitudeVector, TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]

/-- Outward normal derivative on `∂(SphericalCap d r)` of a pullback `f ∘ sphericalCapVal d r`
coming from an intrinsic function `f : S^{d+1} → ℝ` differentiable at the image point. -/
theorem inner_mgradient_comp_sphericalCapVal_unitOutwardNormal (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    {x : SphericalCap d r hr0 hr1} (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))
    (hf : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ) f (sphericalCapVal d r hr0 hr1 x)) :
    inner ℝ (Manifold.mgradient (𝓡∂ (d + 1)) (f ∘ sphericalCapVal d r hr0 hr1) x)
        (unitOutwardNormal hx) =
      inner ℝ (Manifold.mgradient (𝓡 (d + 1)) f (sphericalCapVal d r hr0 hr1 x))
        (colatitudeVector d (sphericalCapVal d r hr0 hr1 x)) := by
  have hcap_md : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 (d + 1)) (sphericalCapVal d r hr0 hr1) x :=
    (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).mdifferentiableAt x
  rw [Manifold.inner_mgradient, Manifold.inner_mgradient, mvfderiv_comp_apply x hf hcap_md,
    mfderiv_sphericalCapVal_unitOutwardNormal d r hr0 hr1 hx]

/-- Directional derivative of `F ∘ Subtype.val` on `S^{d+1}` along `colatitudeVector d q` equals
`fderiv ℝ F q (colatitudeTangent d q)`. -/
theorem inner_mgradient_coe_colatitudeVector (d : ℕ)
    {F : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1}
    (hF : DifferentiableAt ℝ F (q : EuclideanSpace ℝ (Fin (d + 2)))) :
    inner ℝ (Manifold.mgradient (𝓡 (d + 1)) (F ∘ Subtype.val) q) (colatitudeVector d q) =
      fderiv ℝ F (q : EuclideanSpace ℝ (Fin (d + 2))) (colatitudeTangent d q) := by
  have hcoe_md : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2))) q :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  rw [Manifold.inner_mgradient,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hcoe_md (colatitudeVector d q),
    mvfderiv_coe_colatitudeVector]

/-- Outward normal derivative on `∂(SphericalCap d r)` of a function
`F ∘ (↑) ∘ sphericalCapVal d r` coming from an ambient function `F : ℝ^{d+2} → ℝ` differentiable
at the image point. -/
theorem inner_mgradient_sphericalCapVal_unitOutwardNormal (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) {F : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {x : SphericalCap d r hr0 hr1} (hx : x ∈ (𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))
    (hF : DifferentiableAt ℝ F (sphericalCapVal d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2)))) :
    inner ℝ (Manifold.mgradient (𝓡∂ (d + 1)) (fun z ↦ F (sphericalCapVal d r hr0 hr1 z)) x)
        (unitOutwardNormal hx) =
      fderiv ℝ F (sphericalCapVal d r hr0 hr1 x : EuclideanSpace ℝ (Fin (d + 2)))
        (colatitudeTangent d (sphericalCapVal d r hr0 hr1 x)) := by
  have hcoe_md : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2)))
      (sphericalCapVal d r hr0 hr1 x) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  rw [show (fun z ↦ F (sphericalCapVal d r hr0 hr1 z)) =
      (F ∘ Subtype.val) ∘ sphericalCapVal d r hr0 hr1 from rfl,
    inner_mgradient_comp_sphericalCapVal_unitOutwardNormal d r hr0 hr1 hx
      (hF.mdifferentiableAt.comp _ hcoe_md),
    inner_mgradient_coe_colatitudeVector d hF]

end PullbackSphericalCap

/-! ### Section 3: Boundary Diffeomorphism and Boundary Volume Scaling on `∂(SphericalCap d r)` -/

section BoundaryVolume

/-- Canonical `C^∞` diffeomorphism identifying the intrinsic boundary
`∂(SphericalCap d r hr0 hr1)` with the round unit sphere `sphere (0 : ℝ^{d+1}) 1`, preserving
the underlying `ℝ^{d+1}` point. -/
def boundarySphericalCapDiffeomorph (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 where
  toFun := fun y ↦ ⟨(y.1.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))),
    mem_sphere_zero_iff_norm.mpr ((mem_boundary_sphericalCap_iff d r hr0 hr1 y.1).mp y.2)⟩
  invFun := fun z ↦ ⟨WithMetric.toWithMetric (sphericalCapMetric d r hr0 hr1)
    ⟨z.1, sphere_subset_closedBall z.2⟩,
    (mem_boundary_sphericalCap_iff d r hr0 hr1 _).mpr (mem_sphere_zero_iff_norm.mp z.2)⟩
  left_inv := fun y ↦ by ext1; apply WithMetric.ofWithMetric_injective; ext1; rfl
  right_inv := fun z ↦ by ext1; simp
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    exact (contMDiff_subtypeVal_closedBall.of_le le_top).comp
      (WithMetric.contMDiff_ofWithMetric.comp
        (contMDiff_boundaryInclusion (n := d) (M := SphericalCap d r hr0 hr1) (r := ∞) (by simp)))
  contMDiff_invFun := (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (n := d)
      (M := SphericalCap d r hr0 hr1)).mpr <|
    WithMetric.contMDiff_toWithMetric.comp <|
      (TauCeti.contMDiff_iff_comp_subtypeVal_closedBall (n := d + 1)).mpr
        (contMDiff_coe_sphere.of_le le_top)

/-- Ambient `ℝ^{d+1}` coordinate of `boundarySphericalCapDiffeomorph d r hr0 hr1 y`. -/
@[simp]
theorem coe_boundarySphericalCapDiffeomorph_apply (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (y : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))) :
    ((boundarySphericalCapDiffeomorph d r hr0 hr1 y :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))) =
      (y.1.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))) := by rfl

/-- Ambient `ℝ^{d+1}` coordinate of `(boundarySphericalCapDiffeomorph d r hr0 hr1).symm z`. -/
@[simp]
theorem coe_boundarySphericalCapDiffeomorph_symm_apply (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (((boundarySphericalCapDiffeomorph d r hr0 hr1).symm z).1.ofWithMetric :
        EuclideanSpace ℝ (Fin (d + 1))) = z := by rfl

/-- Parallel of latitude embedding `S^d → S^{d+1}` at cap parameter `r ∈ (0, 1)`, sending `z ∈ S^d`
to `(1 + r²)⁻¹ • ((2 r) • equatorLinearIsometry d z + (1 - r²) • e_{d+1})`. -/
def capBoundaryEmbed (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  sphericalCapMap d r hr0 hr1 ⟨z.1, sphere_subset_closedBall z.2⟩

/-- Explicit ambient formula for `capBoundaryEmbed d r hr0 hr1 z`. -/
@[simp]
theorem coe_capBoundaryEmbed (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (capBoundaryEmbed d r hr0 hr1 z : EuclideanSpace ℝ (Fin (d + 2))) =
      (1 + r ^ 2)⁻¹ • ((2 * r) • equatorLinearIsometry d z +
        (1 - r ^ 2) • EuclideanSpace.single (Fin.last (d + 1)) 1) :=
  coe_sphericalCapMap_of_norm_eq_one d r hr0 hr1 (mem_sphere_zero_iff_norm.mp z.2)

/-- Compatibility between `sphericalCapVal` on `∂(SphericalCap d r)` and `capBoundaryEmbed`. -/
@[simp]
theorem sphericalCapVal_boundarySphericalCapDiffeomorph_symm (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalCapVal d r hr0 hr1 ((boundarySphericalCapDiffeomorph d r hr0 hr1).symm z).1 =
      capBoundaryEmbed d r hr0 hr1 z := by rfl

/-- `boundarySphericalCapDiffeomorph` scales tangent inner products on `∂(SphericalCap d r)` by
`(2 * r / (1 + r ^ 2)) ^ 2` relative to the round metric on `S^d`. -/
theorem inner_mfderiv_boundarySphericalCapDiffeomorph (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (y : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))) (v w : TangentSpace (𝓡 d) y) :
    inner ℝ v w = (2 * r / (1 + r ^ 2)) ^ 2 *
      inner ℝ (mfderiv (𝓡 d) (𝓡 d) (boundarySphericalCapDiffeomorph d r hr0 hr1) y v)
        (mfderiv (𝓡 d) (𝓡 d) (boundarySphericalCapDiffeomorph d r hr0 hr1) y w) := by
  let Φ := boundarySphericalCapDiffeomorph d r hr0 hr1
  let ι_bd : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) → SphericalCap d r hr0 hr1 :=
    Subtype.val
  let ι₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) := Subtype.val
  let ι₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 →
      EuclideanSpace ℝ (Fin (d + 2)) := Subtype.val
  have hΦ_md : MDifferentiableAt (𝓡 d) (𝓡 d) Φ y := Φ.contMDiff.mdifferentiable (by simp) y
  have hcoe₁_md : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι₁ (Φ y) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have hLHS : inner ℝ v w =
      inner ℝ (mvfderiv (𝓡 d) ((ι₂ ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) y v)
        (mvfderiv (𝓡 d) ((ι₂ ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) y w) := by
    rw [inner_tangentSpace_boundary y v w,
      ← (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).inner_mfderiv y.1,
      inner_tangentSpace_sphere, mvfderiv_coe_sphericalCapVal_boundary d r hr0 hr1 y v,
      mvfderiv_coe_sphericalCapVal_boundary d r hr0 hr1 y w]; rfl
  have hRHS_sph :
      inner ℝ (mfderiv (𝓡 d) (𝓡 d) Φ y v) (mfderiv (𝓡 d) (𝓡 d) Φ y w) =
        inner ℝ (mvfderiv (𝓡 d) (ι₁ ∘ Φ) y v) (mvfderiv (𝓡 d) (ι₁ ∘ Φ) y w) := by
    rw [inner_tangentSpace_sphere, ← mvfderiv_comp_apply y hcoe₁_md hΦ_md v,
      ← mvfderiv_comp_apply y hcoe₁_md hΦ_md w]
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    (2 * r / (1 + r ^ 2)) • (equatorLinearIsometry d).toContinuousLinearMap
  let c₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
    ((1 - r ^ 2) / (1 + r ^ 2)) • EuclideanSpace.single (Fin.last (d + 1)) 1
  have hfun_eq : ((ι₂ ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) =
      (fun z ↦ L ((ι₁ ∘ Φ) z) + c₀) := by
    funext z
    simp only [Function.comp_apply, ι₂, ι₁, ι_bd, sphericalCapVal, Φ,
      coe_boundarySphericalCapDiffeomorph_apply, L, c₀]
    rw [coe_sphericalCapMap_of_norm_eq_one d r hr0 hr1
      ((mem_boundary_sphericalCap_iff d r hr0 hr1 z.1).mp z.2)]
    ext i; simp [smul_smul, div_eq_inv_mul]
  have hL_mv : ∀ u : TangentSpace (𝓡 d) y,
      mvfderiv (𝓡 d) ((ι₂ ∘ sphericalCapVal d r hr0 hr1) ∘ ι_bd) y u =
      L (mvfderiv (𝓡 d) (ι₁ ∘ Φ) y u) := fun u ↦ by
    rw [hfun_eq, show (fun z ↦ L ((ι₁ ∘ Φ) z) + c₀) =
        (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ L w + c₀) ∘ (ι₁ ∘ Φ) from rfl,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt (L.differentiableAt.add_const c₀)
        (hcoe₁_md.comp y hΦ_md) u]
    simp
  rw [hLHS, hRHS_sph, hL_mv v, hL_mv w]
  simp only [L, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    real_inner_smul_left, real_inner_smul_right, (equatorLinearIsometry d).inner_map_map]
  ring

/-- Integration over `∂(SphericalCap d r hr0 hr1)` reduces to integration over `S^d` multiplied by
`(2 * r / (1 + r ^ 2)) ^ d`, valid for all `d : ℕ` (including `d = 0`). -/
theorem integral_boundarySphericalCap_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (g : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) → F) :
    ∫ y : ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)), g y
        ∂TauCeti.riemannianVolume (𝓡 d)
          ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) =
      (2 * r / (1 + r ^ 2)) ^ d •
        ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ((boundarySphericalCapDiffeomorph d r hr0 hr1).symm z)
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have _ : IsManifold (𝓡 d) 1 ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1)) :=
    IsManifold.of_le (n := ∞) (by decide)
  have _ : IsManifold (𝓡 d) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    IsManifold.of_le (n := ω) (by decide)
  let M_bd := ↥((𝓡∂ (d + 1)).boundary (SphericalCap d r hr0 hr1))
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let gS := sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d)
  let c : ℝ := (2 * r / (1 + r ^ 2)) ^ 2
  have hc_pos : 0 < c := by positivity
  let g_c := gS.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc_pos)
  let Φ := boundarySphericalCapDiffeomorph d r hr0 hr1
  let Ψ : M_bd ≃ₜ WithMetric g_c :=
    { toFun := fun y ↦ WithMetric.toWithMetric g_c (Φ y)
      invFun := fun z ↦ Φ.symm z.ofWithMetric
      left_inv := fun y ↦ Φ.left_inv y
      right_inv := fun z ↦ by simp
      continuous_toFun := WithMetric.continuous_toWithMetric.comp Φ.continuous
      continuous_invFun := Φ.symm.continuous.comp WithMetric.continuous_ofWithMetric }
  have hΨ_inner : ∀ (y : M_bd) (v w : TangentSpace (𝓡 d) y),
      inner ℝ (mfderiv (𝓡 d) (𝓡 d) Ψ y v) (mfderiv (𝓡 d) (𝓡 d) Ψ y w) = inner ℝ v w := by
    intro y v w
    rw [WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner]
    have hcomp : ∀ u : TangentSpace (𝓡 d) y,
        mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric (WithMetric.toWithMetric g_c (Φ y))
          (mfderiv (𝓡 d) (𝓡 d) Ψ y u) =
        mfderiv (𝓡 d) (𝓡 d) Φ y u := fun u ↦ by
      change mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric (WithMetric.toWithMetric g_c (Φ y))
          (mfderiv (𝓡 d) (𝓡 d) (WithMetric.toWithMetric g_c ∘ Φ) y u) = _
      rw [mfderiv_comp y (WithMetric.contMDiff_toWithMetric.mdifferentiable one_ne_zero (Φ y))
        ((Φ.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero y),
        ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    change c * gS.inner (Φ y)
        (mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric (WithMetric.toWithMetric g_c (Φ y))
          (mfderiv (𝓡 d) (𝓡 d) Ψ y v))
        (mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric (WithMetric.toWithMetric g_c (Φ y))
          (mfderiv (𝓡 d) (𝓡 d) Ψ y w)) = inner ℝ v w
    rw [hcomp v, hcomp w]
    change c * inner ℝ (mfderiv (𝓡 d) (𝓡 d) Φ y v) (mfderiv (𝓡 d) (𝓡 d) Φ y w) = inner ℝ v w
    exact (inner_mfderiv_boundarySphericalCapDiffeomorph d r hr0 hr1 y v w).symm
  have hmp_Ψ := Homeomorph.measurePreserving_riemannianVolume Ψ hΨ_inner
  have hpow : c ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) =
      (2 * r / (1 + r ^ 2)) ^ d := by
    rw [finrank_euclideanSpace_fin]; dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  have hint1 : ∫ y : M_bd, g y ∂TauCeti.riemannianVolume (𝓡 d) M_bd =
      ∫ z : WithMetric g_c, g (Φ.symm z.ofWithMetric)
        ∂TauCeti.riemannianVolume (𝓡 d) (WithMetric g_c) := by
    rw [← hmp_Ψ.map_eq, Ψ.measurableEmbedding.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ congrArg g (Φ.left_inv y))
  rw [hint1, WithMetric.integral_riemannianVolume_rescale (fun z : S ↦ g (Φ.symm z)),
    hpow, integral_smul, WithMetric.integral_comp_ofWithMetric gS (fun z : S ↦ g (Φ.symm z))]

/-- Pushforward of `riemannianVolume` on `SphericalCap d r hr0 hr1` along `sphericalCapVal`
equals the round-sphere `riemannianVolume` restricted to
`Set.range (sphericalCapVal d r hr0 hr1)`. -/
theorem map_sphericalCapVal_riemannianVolume (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (TauCeti.riemannianVolume (𝓡∂ (d + 1)) (SphericalCap d r hr0 hr1)).map
        (sphericalCapVal d r hr0 hr1) =
      (TauCeti.riemannianVolume (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).restrict
          (Set.range (sphericalCapVal d r hr0 hr1)) := by
  have hmeas : Measurable (sphericalCapVal d r hr0 hr1) :=
    (contMDiff_sphericalCapVal d r hr0 hr1).continuous.measurable
  ext t ht
  rw [Measure.map_apply hmeas ht, Measure.restrict_apply ht, ← Set.image_preimage_eq_inter_range]
  exact (TauCeti.riemannianVolume_image_of_inner_mfderiv (ht.preimage hmeas)
    (sphericalCapVal_injective d r hr0 hr1).injOn
    fun x _ v w ↦ (isLocalRiemannianIsometry_sphericalCapVal d r hr0 hr1).inner_mfderiv x v w).symm

/-- Integrating `f ∘ sphericalCapVal d r hr0 hr1` over `SphericalCap d r hr0 hr1` equals
integrating `f` over `Set.range (sphericalCapVal d r hr0 hr1)` on `S^{d+1}`. -/
theorem integral_comp_sphericalCapVal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → F) :
    ∫ x : SphericalCap d r hr0 hr1, f (sphericalCapVal d r hr0 hr1 x)
        ∂TauCeti.riemannianVolume (𝓡∂ (d + 1)) (SphericalCap d r hr0 hr1) =
      ∫ q in Set.range (sphericalCapVal d r hr0 hr1), f q
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := by
  have hemb : MeasurableEmbedding (sphericalCapVal d r hr0 hr1) :=
    ((contMDiff_sphericalCapVal d r hr0 hr1).continuous.isClosedEmbedding
      (sphericalCapVal_injective d r hr0 hr1)).measurableEmbedding
  rw [← map_sphericalCapVal_riemannianVolume d r hr0 hr1, hemb.integral_map]

end BoundaryVolume

end PaperLib.Geometry.Riemannian
end
