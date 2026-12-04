/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import PaperLib.Geometry.Complex.RiemannSphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.Topology.Compactification.OnePoint.Antipode

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Chordal Metric Geometry, Antipodal Laws, and Stereographic Equivalence

This module develops the metric, spherical-inner-product, antipodal, Möbius-invariance, and
stereographic-projection properties of the normalized chordal metric `Complex.onePointChordalDist`
on the Riemann sphere `OnePoint ℂ`.

## Main declarations

* `Complex.chordalDist_sq_eq_inner`, `Complex.chordalDist_eq_half_dist`,
  `Complex.chordalDist_eq_zero_iff`, `Complex.chordalDist_pos_iff`: inner-product formula,
  Euclidean sphere metric realization, and positive definiteness of `Complex.onePointChordalDist`.
* `Complex.chordalDist_antipode_self`, `Complex.chordalDist_antipode_left_sq`,
  `Complex.chordalDist_antipode_right_sq`, `Complex.chordalDist_antipode_antipode`: antipodal
  Pythagorean identities and isometry.
* `Complex.norm_sub_eq_chordalDist_div`, `Complex.chordalDist_coe_conj`,
  `Complex.chordalDist_coe_neg`, `Complex.chordalDist_coe_inv`,
  `Complex.chordalDist_coe_inv_zero`: algebraic symmetries and planar-distance recovery.
* `Complex.chordalDist_su2_smul`, `Complex.chordalDist_moebius_su2`: invariance of
  `Complex.onePointChordalDist` under the projective special unitary action $\mathrm{PSU}(2)$.
* `Complex.northPole_mem_sphere`, `Complex.riemannSphereEquiv`,
  `Complex.chordalDist_riemannSphereEquiv`, `Complex.chordalDist_sq_riemannSphereEquiv`:
  stereographic homeomorphism $S^2 \simeq_t \widehat{\mathbb{C}}$ reconciling
  `Complex.stereographicProj` / `Complex.stereographicInv` with `OnePoint.homeomorphSphere` via
  conjugation.
-/

public section

open Filter Matrix Set Topology
open scoped EuclideanSpace InnerProductSpace MatrixGroups OnePoint Real

namespace Complex

/-! ### Inner-product formula and metric definiteness -/

private lemma sphereCoords_coe_inner_coe (z w : ℂ) :
    ⟪WithLp.toLp 2 (OnePoint.sphereCoords (z : OnePoint ℂ)),
      WithLp.toLp 2 (OnePoint.sphereCoords (w : OnePoint ℂ))⟫_ℝ =
      (4 * (z.re * w.re + z.im * w.im) + (‖z‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) /
        ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_coe, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_eq_norm_sq, star_trivial]
  field_simp [hz.ne', hw.ne']
  ring

private lemma sphereCoords_coe_inner_infty (z : ℂ) :
    ⟪WithLp.toLp 2 (OnePoint.sphereCoords (z : OnePoint ℂ)),
      WithLp.toLp 2 (OnePoint.sphereCoords (∞ : OnePoint ℂ))⟫_ℝ =
      (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_coe, OnePoint.sphereCoords_infty, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_eq_norm_sq, star_trivial]
  field_simp [hz.ne']
  ring

/-- Squared chordal distance in terms of the Euclidean inner product on $S^2 \subset
\mathbb{R}^3$. -/
theorem chordalDist_sq_eq_inner (u v : OnePoint ℂ) :
    onePointChordalDist u v ^ 2 =
      (1 - ⟪(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3)),
        (OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2 := by
  induction u using OnePoint.rec with
  | infty =>
    induction v using OnePoint.rec with
    | infty =>
      have hnorm : ‖(OnePoint.homeomorphSphere (∞ : OnePoint ℂ) :
          EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        simpa using (OnePoint.homeomorphSphere (∞ : OnePoint ℂ)).2
      rw [onePointChordalDist_self, real_inner_self_eq_norm_sq, hnorm]
      norm_num
    | coe w =>
      have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
      rw [onePointChordalDist_comm, chordalDist_coe_infty, div_pow, one_pow, Real.sq_sqrt hw.le,
        real_inner_comm, OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
        sphereCoords_coe_inner_infty]
      field_simp [hw.ne']
      ring
  | coe z =>
    induction v using OnePoint.rec with
    | infty =>
      have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [chordalDist_coe_infty, div_pow, one_pow, Real.sq_sqrt hz.le,
        OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
        sphereCoords_coe_inner_infty]
      field_simp [hz.ne']
      ring
    | coe w =>
      have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
      have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
      have hnz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hnzw : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [chordalDist_coe_coe, div_pow, mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hw.le,
        OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
        sphereCoords_coe_inner_coe, hnzw]
      field_simp [hz.ne', hw.ne']
      rw [hnz, hnw]
      ring

/-- Chordal distance is half the ambient Euclidean distance on $S^2 \subset \mathbb{R}^3$. -/
theorem chordalDist_eq_half_dist (u v : OnePoint ℂ) :
    onePointChordalDist u v =
      (1 / 2 : ℝ) * dist (OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3)) := by
  have hu : ‖(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using (OnePoint.homeomorphSphere u).2
  have hv : ‖(OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using (OnePoint.homeomorphSphere v).2
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg u v) (mul_nonneg (by positivity) dist_nonneg)).mp ?_
  rw [chordalDist_sq_eq_inner, mul_pow, dist_eq_norm, norm_sub_sq_real, hu, hv]
  ring

/-- `Complex.onePointChordalDist u v` vanishes if and only if `u = v`. -/
@[simp, grind =]
theorem chordalDist_eq_zero_iff (u v : OnePoint ℂ) :
    onePointChordalDist u v = 0 ↔ u = v := by
  rw [chordalDist_eq_half_dist, mul_eq_zero]
  simp [dist_eq_zero, OnePoint.sphereCoords_injective.eq_iff]

/-- `Complex.onePointChordalDist u v` is strictly positive if and only if `u ≠ v`. -/
theorem chordalDist_pos_iff {u v : OnePoint ℂ} :
    0 < onePointChordalDist u v ↔ u ≠ v := by
  rw [lt_iff_le_and_ne, and_iff_right (onePointChordalDist_nonneg u v), ne_comm,
    ne_eq, chordalDist_eq_zero_iff]

/-! ### Antipodal identities and isometry -/

private lemma toLp_neg_sphereCoords (u : OnePoint ℂ) :
    WithLp.toLp 2 (-OnePoint.sphereCoords u) =
      -(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  simp [OnePoint.coe_homeomorphSphere]

/-- Antipodal points on the Riemann sphere have chordal distance $1$. -/
@[simp]
theorem chordalDist_antipode_self (u : OnePoint ℂ) :
    onePointChordalDist (OnePoint.antipode u) u = 1 := by
  have hu : ‖(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using (OnePoint.homeomorphSphere u).2
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg _ _) zero_le_one).mp ?_
  rw [chordalDist_sq_eq_inner, OnePoint.coe_homeomorphSphere,
    OnePoint.sphereCoords_antipode, toLp_neg_sphereCoords, inner_neg_left,
    real_inner_self_eq_norm_sq, hu]
  norm_num

/-- Pythagorean identity for the chordal distance after taking the antipode on the left. -/
theorem chordalDist_antipode_left_sq (u v : OnePoint ℂ) :
    onePointChordalDist (OnePoint.antipode u) v ^ 2 = 1 - onePointChordalDist u v ^ 2 := by
  rw [chordalDist_sq_eq_inner, chordalDist_sq_eq_inner, OnePoint.coe_homeomorphSphere,
    OnePoint.sphereCoords_antipode, toLp_neg_sphereCoords, inner_neg_left]
  ring

/-- Pythagorean identity for the chordal distance after taking the antipode on the right. -/
theorem chordalDist_antipode_right_sq (u v : OnePoint ℂ) :
    onePointChordalDist u (OnePoint.antipode v) ^ 2 = 1 - onePointChordalDist u v ^ 2 := by
  rw [onePointChordalDist_comm u (OnePoint.antipode v), chordalDist_antipode_left_sq,
    onePointChordalDist_comm]

/-- The antipodal map is a global isometry for `Complex.onePointChordalDist`. -/
@[simp]
theorem chordalDist_antipode_antipode (u v : OnePoint ℂ) :
    onePointChordalDist (OnePoint.antipode u) (OnePoint.antipode v) = onePointChordalDist u v := by
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (onePointChordalDist_nonneg _ _)).mp ?_
  rw [chordalDist_antipode_left_sq, chordalDist_antipode_right_sq]
  ring

/-! ### Algebraic formulas, conjugation, negation, and inversion -/

/-- Planar Euclidean distance recovered from chordal distances to each other and to $\infty$. -/
theorem norm_sub_eq_chordalDist_div (z w : ℂ) :
    ‖z - w‖ = onePointChordalDist z w / (onePointChordalDist z ∞ * onePointChordalDist w ∞) := by
  have hz : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hw : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [chordalDist_coe_coe, chordalDist_coe_infty, chordalDist_coe_infty]
  field_simp [hz.ne', hw.ne']

/-- Complex conjugation preserves `Complex.onePointChordalDist` on finite points. -/
theorem chordalDist_coe_conj (z w : ℂ) :
    onePointChordalDist (star z : ℂ) (star w : ℂ) = onePointChordalDist z w := by
  rw [chordalDist_coe_coe, chordalDist_coe_coe, ← star_sub, norm_star, norm_star, norm_star]

@[simp]
theorem chordalDist_coe_starRingEnd (z w : ℂ) :
    onePointChordalDist ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)
      ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) = onePointChordalDist z w :=
  chordalDist_coe_conj z w

/-- Complex conjugation `OnePoint.map star` is an isometry for `Complex.onePointChordalDist`. -/
theorem chordalDist_map_star (u v : OnePoint ℂ) :
    onePointChordalDist (OnePoint.map star u) (OnePoint.map star v) = onePointChordalDist u v := by
  induction u using OnePoint.rec with
  | infty =>
    induction v using OnePoint.rec with
    | infty => simp
    | coe w =>
      rw [OnePoint.map_infty, OnePoint.map_some, onePointChordalDist_comm,
        onePointChordalDist_comm _ (w : _),
        chordalDist_coe_infty, chordalDist_coe_infty, norm_star]
  | coe z =>
    induction v using OnePoint.rec with
    | infty =>
      rw [OnePoint.map_infty, OnePoint.map_some, chordalDist_coe_infty, chordalDist_coe_infty,
        norm_star]
    | coe w =>
      simpa only [OnePoint.map_some] using chordalDist_coe_conj z w

@[simp]
theorem chordalDist_map_starRingEnd (u v : OnePoint ℂ) :
    onePointChordalDist (OnePoint.map (starRingEnd ℂ) u) (OnePoint.map (starRingEnd ℂ) v) =
      onePointChordalDist u v :=
  chordalDist_map_star u v

/-- Negation preserves `Complex.onePointChordalDist` on finite points. -/
@[simp]
theorem chordalDist_coe_neg (z w : ℂ) :
    onePointChordalDist (-z : ℂ) (-w : ℂ) = onePointChordalDist z w := by
  rw [chordalDist_coe_coe, chordalDist_coe_coe, neg_sub_neg, norm_neg, norm_neg, norm_sub_rev]

/-- Complex inversion $z \mapsto z^{-1}$ preserves `Complex.onePointChordalDist` on
$\mathbb{C}^\times$. -/
theorem chordalDist_coe_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    onePointChordalDist (z⁻¹ : ℂ) (w⁻¹ : ℂ) = onePointChordalDist z w := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1w : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1zi : 0 < 1 + ‖z⁻¹‖ ^ 2 := by positivity
  have h1wi : 0 < 1 + ‖w⁻¹‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (onePointChordalDist_nonneg _ _)).mp ?_
  rw [chordalDist_coe_coe, chordalDist_coe_coe, div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt h1zi.le, Real.sq_sqrt h1wi.le, Real.sq_sqrt h1z.le, Real.sq_sqrt h1w.le,
    inv_sub_inv hz hw, norm_div, norm_mul, div_pow, mul_pow, norm_inv, norm_inv,
    inv_pow, inv_pow, norm_sub_rev]
  field_simp [hnz.ne', hnw.ne', h1z.ne', h1w.ne']
  ring

/-- Complex inversion maps the chordal distance to $0$ to the chordal distance to $\infty$. -/
theorem chordalDist_coe_inv_zero {z : ℂ} (hz : z ≠ 0) :
    onePointChordalDist (z⁻¹ : ℂ) ((0 : ℂ) : OnePoint ℂ) = onePointChordalDist z ∞ := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1zi : 0 < 1 + ‖z⁻¹‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (onePointChordalDist_nonneg _ _)).mp ?_
  rw [chordalDist_coe_zero, chordalDist_coe_infty, div_pow, div_pow, one_pow,
    Real.sq_sqrt h1zi.le, Real.sq_sqrt h1z.le, norm_inv, inv_pow]
  field_simp [hnz.ne', h1z.ne']
  ring

/-! ### Invariance under $\mathrm{SU}(2)$ Möbius transformations -/

/-- The $\mathrm{PSU}(2)$ Möbius action preserves `Complex.onePointChordalDist`. -/
theorem chordalDist_su2_smul (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (u v : OnePoint ℂ) :
    onePointChordalDist (Matrix.specialUnitaryGroup.toPSL g • u)
      (Matrix.specialUnitaryGroup.toPSL g • v) = onePointChordalDist u v := by
  refine (sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (onePointChordalDist_nonneg _ _)).mp ?_
  rw [chordalDist_sq_eq_inner, chordalDist_sq_eq_inner]
  have hinner :
      ⟪(OnePoint.homeomorphSphere (Matrix.specialUnitaryGroup.toPSL g • u) :
          EuclideanSpace ℝ (Fin 3)),
        (OnePoint.homeomorphSphere (Matrix.specialUnitaryGroup.toPSL g • v) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3)),
        (OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    simp only [OnePoint.coe_homeomorphSphere, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul, TauCeti.SU2.coe_toSO3]
    exact TauCeti.dotProduct_pauliRotation_mulVec _ _ _
  rw [hinner]

/-- Explicit fractional-linear $\mathrm{SU}(2)$ Möbius transformations preserve
`Complex.onePointChordalDist`. -/
theorem chordalDist_moebius_su2 {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {z w : ℂ}
    (hz : -star β * z + star α ≠ 0) (hw : -star β * w + star α ≠ 0) :
    onePointChordalDist (((α * z + β) / (-star β * z + star α) : ℂ) : OnePoint ℂ)
      (((α * w + β) / (-star β * w + star α) : ℂ) : OnePoint ℂ) =
      onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) := by
  let g : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨su2Matrix α β, (su2Matrix_mem_specialUnitaryGroup_iff α β).mpr hαβ⟩
  have hsmul (ζ : ℂ) (hζ : -star β * ζ + star α ≠ 0) :
      Matrix.specialUnitaryGroup.toPSL g • (ζ : OnePoint ℂ) =
        (((α * ζ + β) / (-star β * ζ + star α) : ℂ) : OnePoint ℂ) := by
    rw [Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.specialUnitaryGroup.coe_toSL, g, su2Matrix_def, hζ, ↓reduceIte]
  rw [← hsmul z hz, ← hsmul w hw]
  exact chordalDist_su2_smul g (z : OnePoint ℂ) (w : OnePoint ℂ)

/-! ### Stereographic homeomorphism $S^2 \simeq_t \widehat{\mathbb{C}}$ -/

/-- The north pole $(0, 0, 1)$ lies on the unit sphere in $\mathbb{R}^3$. -/
theorem northPole_mem_sphere :
    WithLp.toLp 2 ![0, 0, (1 : ℝ)] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  EuclideanSpace.toLp_mem_sphere_zero_one_iff.mpr (by simp [dotProduct, Fin.sum_univ_three])

/-- The image of `Complex.stereographicInv` lies on the unit sphere in $\mathbb{R}^3$. -/
theorem stereographicInv_mem_sphere (z : ℂ) :
    WithLp.toLp 2 (stereographicInv z) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff, dotProduct, Fin.sum_univ_three]
  simpa only [← sq] using stereographicInv_norm_sq z

private noncomputable def onePointStarHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := OnePoint.map star
  invFun := OnePoint.map star
  left_inv := TauCeti.onePointMap_involutive star_star
  right_inv := TauCeti.onePointMap_involutive star_star
  continuous_toFun :=
    TauCeti.continuous_onePointMap_of_isProperMap Complex.conjCLE.toHomeomorph.isProperMap
  continuous_invFun :=
    TauCeti.continuous_onePointMap_of_isProperMap Complex.conjCLE.toHomeomorph.isProperMap

/-- Stereographic homeomorphism from the unit sphere $S^2 \subset \mathbb{R}^3$ onto the
Riemann sphere `OnePoint ℂ`, sending $(0, 0, 1)$ to $\infty$ and $x \neq (0, 0, 1)$ to
`Complex.stereographicProj x`. -/
noncomputable def riemannSphereEquiv :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ :=
  OnePoint.homeomorphSphere.symm.trans onePointStarHomeomorph

/-- Function-level unfolding of `Complex.riemannSphereEquiv`. -/
theorem riemannSphereEquiv_def :
    ⇑riemannSphereEquiv = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      OnePoint.map star (OnePoint.homeomorphSphere.symm x) := (rfl)

/-- Pointwise application formula for `Complex.riemannSphereEquiv`. -/
theorem riemannSphereEquiv_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    riemannSphereEquiv x = OnePoint.map star (OnePoint.homeomorphSphere.symm x) := (rfl)

private lemma sphereCoords_star_eq_stereographicInv (z : ℂ) :
    OnePoint.sphereCoords ((star z : ℂ) : OnePoint ℂ) = stereographicInv z := by
  rw [OnePoint.sphereCoords_coe]
  ext i
  fin_cases i
  · simp [stereographicInv_zero, Complex.normSq_eq_norm_sq]
    ring
  · simp [stereographicInv_one, Complex.normSq_eq_norm_sq]
    ring
  · simp [stereographicInv_two, Complex.normSq_eq_norm_sq]
    ring

/-- The inverse of `Complex.riemannSphereEquiv` sends $\infty$ to the north pole $(0, 0, 1)$. -/
@[simp]
theorem riemannSphereEquiv_symm_infty :
    riemannSphereEquiv.symm (∞ : OnePoint ℂ) =
      ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩ := by
  apply Subtype.ext
  have h0 : (riemannSphereEquiv.symm (∞ : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      (OnePoint.homeomorphSphere (OnePoint.map star (∞ : OnePoint ℂ)) :
        EuclideanSpace ℝ (Fin 3)) := rfl
  rw [h0, OnePoint.map_infty, OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_infty]

/-- Coerced coordinates of `riemannSphereEquiv.symm ∞` in $\mathbb{R}^3$. -/
theorem coe_riemannSphereEquiv_symm_infty :
    (riemannSphereEquiv.symm (∞ : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![0, 0, 1] := by
  rw [riemannSphereEquiv_symm_infty]

/-- The inverse of `Complex.riemannSphereEquiv` sends a finite point $z \in \mathbb{C}$ to
`Complex.stereographicInv z` on $S^2$. -/
@[simp]
theorem riemannSphereEquiv_symm_coe (z : ℂ) :
    riemannSphereEquiv.symm (z : OnePoint ℂ) =
      ⟨WithLp.toLp 2 (stereographicInv z), stereographicInv_mem_sphere z⟩ := by
  apply Subtype.ext
  have h0 : (riemannSphereEquiv.symm (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      (OnePoint.homeomorphSphere (OnePoint.map star (z : OnePoint ℂ)) :
        EuclideanSpace ℝ (Fin 3)) := rfl
  rw [h0, OnePoint.map_some, OnePoint.coe_homeomorphSphere,
    sphereCoords_star_eq_stereographicInv]

/-- Coerced coordinates of `riemannSphereEquiv.symm z` in $\mathbb{R}^3$. -/
theorem coe_riemannSphereEquiv_symm_coe (z : ℂ) :
    (riemannSphereEquiv.symm (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (stereographicInv z) := by
  rw [riemannSphereEquiv_symm_coe]

/-- `Complex.riemannSphereEquiv` maps the north pole $(0, 0, 1)$ to $\infty$. -/
@[simp]
theorem riemannSphereEquiv_northPole :
    riemannSphereEquiv ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩ = ∞ := by
  rw [← riemannSphereEquiv_symm_infty, riemannSphereEquiv.apply_symm_apply]

/-- `Complex.riemannSphereEquiv` maps `Complex.stereographicInv z` back to `(z : OnePoint ℂ)`.
-/
@[simp]
theorem riemannSphereEquiv_stereographicInv (z : ℂ) :
    riemannSphereEquiv ⟨WithLp.toLp 2 (stereographicInv z), stereographicInv_mem_sphere z⟩ =
      (z : OnePoint ℂ) := by
  rw [← riemannSphereEquiv_symm_coe, riemannSphereEquiv.apply_symm_apply]

/-- Away from the north pole $(0, 0, 1)$, `Complex.riemannSphereEquiv` acts by
`Complex.stereographicProj`. -/
theorem riemannSphereEquiv_of_ne {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ≠ ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩) :
    riemannSphereEquiv x =
      (stereographicProj (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) : OnePoint ℂ) := by
  have hx_norm :
      (x : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 ^ 2 = 1 := by
    have hs : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      simp [mem_sphere_zero_iff_norm.mp x.2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hs
    simp only [Real.norm_eq_abs, sq_abs] at hs
    exact hs
  have hx2 : (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 ≠ 1 := by
    intro h2
    have h01 : (x : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 = 0 := by
      rw [h2] at hx_norm
      linarith
    have h0 : (x : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 0 := by
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)).ofLp 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)).ofLp 1)]
    have h1 : (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 = 0 := by
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)).ofLp 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)).ofLp 1)]
    apply hx
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  have hinv := stereographicInv_stereographicProj hx_norm hx2
  rw [← riemannSphereEquiv_stereographicInv (stereographicProj (WithLp.ofLp
    (x : EuclideanSpace ℝ (Fin 3))))]
  congr 1
  apply Subtype.ext
  ext i
  exact (congrFun hinv i).symm

/-- `Complex.riemannSphereEquiv.symm` reconciles with `OnePoint.homeomorphSphere` via complex
conjugation `OnePoint.map star`. -/
theorem riemannSphereEquiv_symm_conj (u : OnePoint ℂ) :
    riemannSphereEquiv.symm (OnePoint.map star u) = OnePoint.homeomorphSphere u := by
  have h0 : riemannSphereEquiv.symm (OnePoint.map star u) =
      OnePoint.homeomorphSphere (OnePoint.map star (OnePoint.map star u)) := rfl
  rw [h0, TauCeti.onePointMap_involutive star_star u]

@[simp]
theorem riemannSphereEquiv_symm_starRingEnd (u : OnePoint ℂ) :
    riemannSphereEquiv.symm (OnePoint.map (starRingEnd ℂ) u) = OnePoint.homeomorphSphere u :=
  riemannSphereEquiv_symm_conj u

/-- Chordal distance pulled back along `Complex.riemannSphereEquiv` equals half the ambient
Euclidean distance on $S^2$. -/
theorem chordalDist_riemannSphereEquiv
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    onePointChordalDist (riemannSphereEquiv x) (riemannSphereEquiv y) =
      (1 / 2 : ℝ) * dist (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [riemannSphereEquiv_apply, riemannSphereEquiv_apply, chordalDist_map_star,
    chordalDist_eq_half_dist, OnePoint.homeomorphSphere.apply_symm_apply,
    OnePoint.homeomorphSphere.apply_symm_apply]

/-- Squared chordal distance pulled back along `Complex.riemannSphereEquiv` in terms of the
Euclidean inner product on $S^2$. -/
theorem chordalDist_sq_riemannSphereEquiv
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    onePointChordalDist (riemannSphereEquiv x) (riemannSphereEquiv y) ^ 2 =
      (1 - ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  rw [chordalDist_riemannSphereEquiv, mul_pow, dist_eq_norm, norm_sub_sq_real, hx, hy]
  ring

/-! ### Explicit non-vacuity witnesses -/

/-- Exact chordal distance between $0$ and $1$: $d_{\chi}(0, 1) = 1 / \sqrt{2}$. -/
theorem chordalDist_zero_one :
    onePointChordalDist ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) = 1 / Real.sqrt 2 := by
  rw [chordalDist_coe_one]
  norm_num

/-- Exact chordal distance between $0$ and $\infty$: $d_{\chi}(0, \infty) = 1$. -/
theorem chordalDist_zero_infty :
    onePointChordalDist ((0 : ℂ) : OnePoint ℂ) (∞ : OnePoint ℂ) = 1 := by
  rw [chordalDist_coe_infty]
  norm_num

/-- Exact chordal distance between $1$ and $\infty$: $d_{\chi}(1, \infty) = 1 / \sqrt{2}$. -/
theorem chordalDist_one_infty :
    onePointChordalDist ((1 : ℂ) : OnePoint ℂ) (∞ : OnePoint ℂ) = 1 / Real.sqrt 2 := by
  rw [chordalDist_coe_infty]
  norm_num

end Complex
