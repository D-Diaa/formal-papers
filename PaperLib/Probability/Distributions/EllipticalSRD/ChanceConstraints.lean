/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.EllipticalSRD.Variance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Chi.Basic

/-!
# SRD Gradient Formulas, Prékopa–Leindler Convexity, and Weak Semicontinuity

Exact Fréchet derivatives and `C¹` regularity for single-ray and finite-sample spherical-radial
decomposition (SRD) probability estimators on polyhedral and bilinear-affine chance constraints,
Prékopa–Leindler convexity of multivariate Gaussian and log-concave chance constraints, weak
sequential upper semicontinuity via weak lower semicontinuity of convex functions, and concrete
non-vacuity and sharpness benchmarks on `EuclideanSpace ℝ (Fin 2)`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.chiRayFDeriv`: explicit Fréchet derivative of a single
  affine-in-uncertainty ray probability under the unit-scale chi distribution.
* `PaperLib.ProbabilityTheory.srdAffineEstimator`,
  `PaperLib.ProbabilityTheory.srdAffineEstimatorFDeriv`: finite-sample SRD estimator for
  max-of-affine constraints and its active-index averaged Fréchet derivative.

## Main results

* `PaperLib.ProbabilityTheory.hasDerivAt_extendedCdf_chiMeasure`,
  `PaperLib.ProbabilityTheory.contDiffAt_extendedCdf_chiMeasure`: exact derivative
  `chiPDFReal k 1 r` and `C¹` regularity of `t ↦ extendedCdf (chiMeasure k 1) (ENNReal.ofReal t)`
  on `(0, ∞)`.
* `PaperLib.ProbabilityTheory.hasStrictFDerivAt_extendedCdf_chiMeasure_rayRadius_affine`,
  `PaperLib.ProbabilityTheory.contDiffAt_extendedCdf_chiMeasure_rayRadius_affine`: explicit
  Fréchet derivative formula and `C¹` regularity for single affine-in-uncertainty ray
  probabilities.
* `PaperLib.ProbabilityTheory.hasStrictFDerivAt_srdAffineEstimator`,
  `PaperLib.ProbabilityTheory.contDiffAt_srdAffineEstimator`: strict Fréchet differentiability
  and `C¹` regularity of finite-sample SRD estimators away from active-index ties.
* `PaperLib.ProbabilityTheory.hasPrekopaLeindler_gaussianReal_std`,
  `PaperLib.ProbabilityTheory.hasPrekopaLeindler_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.convex_setOf_chanceConstraint_of_hasLaw`,
  `PaperLib.ProbabilityTheory.convex_setOf_multivariateGaussian_chanceConstraint`: Prékopa–Leindler
  property for standard and multivariate Gaussians and convexity of chance-constrained feasible
  sets.
* `PaperLib.ProbabilityTheory.limsup_measureReal_le_of_ae_liminf_le`,
  `PaperLib.ProbabilityTheory.weaklySeqLowerSemicontinuous_of_convex_continuous`,
  `PaperLib.ProbabilityTheory.limsup_chanceConstraint_le_of_weak_tendsto`,
  `PaperLib.ProbabilityTheory.mem_chanceConstraint_of_weak_tendsto`: reverse-Fatou upper
  semicontinuity and weak sequential closedness of convex continuous chance constraints.
* `PaperLib.ProbabilityTheory.rayRadius_norm_le_eq`,
  `PaperLib.ProbabilityTheory.variance_srd_centeredBall_eq_zero`,
  `PaperLib.ProbabilityTheory.stdGaussian_halfspace_fin_two_eq_half`,
  `PaperLib.ProbabilityTheory.triangle_satisfiesRank2CQ_fin_two`: concrete benchmarks on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 4, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
  Springer, Corollary 3.9.
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  second edition (1994), Wiley, Chapter 18.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Third Edition,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* A. Prékopa, *Logarithmic concave measures with application to stochastic programming*, Acta
  Scientiarum Mathematicarum **32** (1971), 301–316.
* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series **28**, Princeton
  University Press, Sections 7 and 10, ISBN 0-691-08069-0.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York, Ch. 3,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in
  Mathematics, Cambridge University Press, doi:10.1017/CBO9780511910135.

## Tags

spherical-radial decomposition, chance constraints, Fréchet derivative, Prékopa–Leindler inequality,
weak semicontinuity
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Differentiability and Explicit Gradients of Chi SRD Estimators -/

section SRDDifferentiability

/-- For `0 < k` and `0 < r`, the unit-scale chi extended CDF `t ↦ extendedCdf (chiMeasure k 1)
(ENNReal.ofReal t)` is differentiable at `r` with derivative `chiPDFReal k 1 r`. -/
theorem hasDerivAt_extendedCdf_chiMeasure {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt
      (fun t ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (ENNReal.ofReal t))
      (TauCeti.Probability.chiPDFReal k 1 r) r := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk.le one_pos
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
  have hgam := (TauCeti.hasDerivAt_regularizedGamma (half_pos hk)
    (by positivity : 0 < r ^ 2 / 2)).comp r hsq
  have hval : ((r ^ 2 / 2) ^ (k / 2 - 1) * Real.exp (-(r ^ 2 / 2)) / Real.Gamma (k / 2)) * r =
      TauCeti.Probability.chiPDFReal k 1 r := by
    rw [TauCeti.Probability.chiPDFReal_of_pos hk one_pos hr, div_one, div_one,
      Real.div_rpow (sq_nonneg r) two_pos.le]
    have hpow_r : (r ^ 2) ^ (k / 2 - 1) = r ^ (k - 2) := by
      have h2 : ((2 : ℕ) : ℝ) * (k / 2 - 1) = k - 2 := by norm_num; ring
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, h2]
    have hpow_2 : (2 : ℝ) ^ (k / 2 - 1) = ((2 : ℝ) ^ (1 - k / 2))⁻¹ := by
      rw [← Real.rpow_neg two_pos.le]
      congr 1
      ring
    have hrpow_mul : r ^ (k - 2) * r = r ^ (k - 1) := by
      conv_rhs => rw [show k - 1 = (k - 2) + 1 by ring]
      rw [Real.rpow_add hr, Real.rpow_one]
    have hexp : -(r ^ 2 / 2) = -r ^ 2 / 2 := (neg_div 2 (r ^ 2)).symm
    rw [hpow_r, hpow_2, div_inv_eq_mul, hexp]
    calc
      (r ^ (k - 2) * 2 ^ (1 - k / 2) * Real.exp (-r ^ 2 / 2) / Real.Gamma (k / 2)) * r
          = 2 ^ (1 - k / 2) / Real.Gamma (k / 2) * (r ^ (k - 2) * r) * Real.exp (-r ^ 2 / 2) := by
            ring
      _ = 2 ^ (1 - k / 2) / Real.Gamma (k / 2) * r ^ (k - 1) * Real.exp (-r ^ 2 / 2) := by
            rw [hrpow_mul]
  have hev : (fun t ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (ENNReal.ofReal t)) =ᶠ[𝓝 r]
      (fun t ↦ TauCeti.regularizedGamma (k / 2) (t ^ 2 / 2)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    rw [extendedCdf_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le,
      TauCeti.Probability.cdf_chiMeasure_eq hk one_pos, ite_eq_right (not_lt.2 ht.le), div_one]
  exact (hgam.congr_deriv hval).congr_of_eventuallyEq hev

/-- For `0 < k` and `0 < r`, `t ↦ extendedCdf (chiMeasure k 1) (ENNReal.ofReal t)` is `C¹` at `r`.
-/
@[fun_prop]
theorem contDiffAt_extendedCdf_chiMeasure {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ContDiffAt ℝ 1
      (fun t ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (ENNReal.ofReal t)) r := by
  rw [contDiffAt_one_iff]
  refine ⟨fun t ↦ TauCeti.Probability.chiPDFReal k 1 t • ContinuousLinearMap.id ℝ ℝ,
    Ioi 0, isOpen_Ioi.mem_nhds hr, ?_, fun t ht ↦ ?_⟩
  · have hcont : ContinuousOn (TauCeti.Probability.chiPDFReal k 1) (Ioi 0) := by
      have hcongr : EqOn (TauCeti.Probability.chiPDFReal k 1)
          (fun t : ℝ ↦ (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) *
            t ^ (k - 1) * Real.exp (-t ^ 2 / 2)) (Ioi 0) := fun t ht ↦ by
        rw [TauCeti.Probability.chiPDFReal_of_pos hk one_pos ht, div_one, div_one]
      refine ContinuousOn.congr ?_ hcongr
      intro t ht
      refine ContinuousWithinAt.mul ?_ (by fun_prop)
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (ne_of_gt ht))).continuousWithinAt
    exact hcont.smul continuousOn_const
  · convert (hasDerivAt_extendedCdf_chiMeasure hk ht).hasFDerivAt using 1
    ext
    simp [smul_eq_mul]

/-- Explicit Fréchet derivative of `x ↦ extendedCdf (chiMeasure k 1) (rayRadius (fun z ↦ (A₀ +
A₁ x) z + φ x + β) m w)` at `x`, for `c x := -((A₀ + A₁ x) m + φ x + β)` and
`d x := (A₀ + A₁ x) w`. -/
@[expose]
def chiRayFDeriv {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) (x : X) : StrongDual ℝ X :=
  let c : ℝ := -((A₀ + A₁ x) m + φ x + β)
  let d : ℝ := (A₀ + A₁ x) w
  let c' : StrongDual ℝ X := -(A₁.flip m + φ)
  let d' : StrongDual ℝ X := A₁.flip w
  (TauCeti.Probability.chiPDFReal k 1 (c / d) / d ^ 2) • (d • c' - c • d')

/-- Evaluation of `chiRayFDeriv` at a tangent vector `h : X`. -/
theorem chiRayFDeriv_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) (x h : X) :
    chiRayFDeriv k m w A₀ A₁ φ β x h =
      (TauCeti.Probability.chiPDFReal k 1
        (-((A₀ + A₁ x) m + φ x + β) / (A₀ + A₁ x) w) / ((A₀ + A₁ x) w) ^ 2) *
        ((A₀ + A₁ x) w * (-((A₁ h) m + φ h)) -
          (-((A₀ + A₁ x) m + φ x + β)) * ((A₁ h) w)) := by
  simp only [chiRayFDeriv, smul_apply, sub_apply, neg_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]

section AffineHelpers

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineMean_eq (m : E) (A₀ : StrongDual ℝ E)
    (A₁ : X →L[ℝ] StrongDual ℝ E) (φ : StrongDual ℝ X) (β : ℝ) :
    (fun y ↦ (A₀ + A₁ y) m + φ y + β) = fun y ↦ (A₁.flip m + φ) y + (A₀ m + β) := by
  ext y; simp; ring

private lemma affineSlope_eq (w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E) :
    (fun y ↦ (A₀ + A₁ y) w) = fun y ↦ A₀ w + (A₁.flip w) y := by
  ext y; simp

private lemma continuousAt_affineMean (m : E) (A₀ : StrongDual ℝ E)
    (A₁ : X →L[ℝ] StrongDual ℝ E) (φ : StrongDual ℝ X) (β : ℝ) (x : X) :
    ContinuousAt (fun y ↦ (A₀ + A₁ y) m + φ y + β) x := by
  rw [affineMean_eq]
  exact ((A₁.flip m + φ).continuous.continuousAt).add continuousAt_const

private lemma continuousAt_affineSlope (w : E) (A₀ : StrongDual ℝ E)
    (A₁ : X →L[ℝ] StrongDual ℝ E) (x : X) :
    ContinuousAt (fun y ↦ (A₀ + A₁ y) w) x := by
  rw [affineSlope_eq]
  exact continuousAt_const.add (A₁.flip w).continuous.continuousAt

private lemma convexOn_affine (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) (y : X) :
    ConvexOn ℝ univ (fun z ↦ (A₀ + A₁ y) z + φ y + β) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a c ha hc hac ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have hbc : a * (φ y + β) + c * (φ y + β) = φ y + β := by rw [← add_mul, hac, one_mul]
  linarith

private lemma rayRadius_affine_pos (m w : E) (A₀ : StrongDual ℝ E)
    (A₁ : X →L[ℝ] StrongDual ℝ E) (φ : StrongDual ℝ X) (β : ℝ) {y : X}
    (hm : (A₀ + A₁ y) m + φ y + β < 0) (hd : 0 < (A₀ + A₁ y) w) :
    rayRadius (fun z ↦ (A₀ + A₁ y) z + φ y + β) m w =
      ENNReal.ofReal (-((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w) := by
  have h := rayRadius_affine_eq (A₀ + A₁ y).toLinearMap (φ y + β) (m := m)
    (by simpa [add_assoc] using hm) w
  have h' : rayRadius (fun z ↦ (A₀ + A₁ y) z + (φ y + β)) m w =
      ENNReal.ofReal (-((A₀ + A₁ y) m + (φ y + β)) / (A₀ + A₁ y) w) := by
    simpa only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe] using
      h.trans (ite_eq_left hd)
  simpa only [add_assoc] using h'

private lemma rayRadius_affine_nonpos (m w : E) (A₀ : StrongDual ℝ E)
    (A₁ : X →L[ℝ] StrongDual ℝ E) (φ : StrongDual ℝ X) (β : ℝ) {y : X}
    (hm : (A₀ + A₁ y) m + φ y + β < 0) (hd : ¬ 0 < (A₀ + A₁ y) w) :
    rayRadius (fun z ↦ (A₀ + A₁ y) z + φ y + β) m w = ⊤ := by
  have h := rayRadius_affine_eq (A₀ + A₁ y).toLinearMap (φ y + β) (m := m)
    (by simpa [add_assoc] using hm) w
  have h' : rayRadius (fun z ↦ (A₀ + A₁ y) z + (φ y + β)) m w = ⊤ := by
    simpa only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe] using
      h.trans (ite_eq_right hd)
  simpa only [add_assoc] using h'

end AffineHelpers

section SingleRayAffine

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_chiRayRatio
    (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) {x : X} (hd : (A₀ + A₁ x) w ≠ 0) :
    HasFDerivAt
      (fun y ↦ -((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w)
      ((1 / ((A₀ + A₁ x) w) ^ 2) •
        ((A₀ + A₁ x) w • -(A₁.flip m + φ) - (-((A₀ + A₁ x) m + φ x + β)) • A₁.flip w)) x := by
  let c : X → ℝ := fun y ↦ -((A₀ + A₁ y) m + φ y + β)
  let d : X → ℝ := fun y ↦ (A₀ + A₁ y) w
  let c' : StrongDual ℝ X := -(A₁.flip m + φ)
  let d' : StrongDual ℝ X := A₁.flip w
  have hc : HasFDerivAt c c' x := by
    have hceq : c = fun y ↦ -((A₁.flip m + φ) y + (A₀ m + β)) :=
      congrArg (Neg.neg ∘ ·) (affineMean_eq m A₀ A₁ φ β)
    rw [hceq]
    exact (((A₁.flip m + φ).hasFDerivAt).add_const (A₀ m + β)).neg
  have hd_fderiv : HasFDerivAt d d' x := by
    change HasFDerivAt (fun y ↦ (A₀ + A₁ y) w) (A₁.flip w) x
    rw [affineSlope_eq]
    exact (A₁.flip w).hasFDerivAt.const_add (A₀ w)
  have hinv : HasFDerivAt (fun y ↦ (d y)⁻¹) (-(d x ^ 2)⁻¹ • d') x := by
    change HasFDerivAt ((fun y ↦ y⁻¹) ∘ d) (-(d x ^ 2)⁻¹ • d') x
    simpa only [smul_eq_mul] using (hasDerivAt_inv hd).comp_hasFDerivAt x hd_fderiv
  have hmul := hc.fun_mul hinv
  have hdiv_eq : (fun y ↦ c y * (d y)⁻¹) =
      fun y ↦ -((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w := by
    ext y; simp [c, d, div_eq_mul_inv]
  rw [hdiv_eq] at hmul
  convert hmul using 1
  ext h
  simp only [c, d, c', d', smul_apply, sub_apply, neg_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  field_simp [hd]
  ring

private theorem contDiffAt_chiRayRatio
    (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) {x : X} (hd : (A₀ + A₁ x) w ≠ 0) :
    ContDiffAt ℝ 1 (fun y ↦ -((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w) x := by
  have hc : ContDiffAt ℝ 1 (fun y ↦ -((A₀ + A₁ y) m + φ y + β)) x := by
    have hceq : (fun y ↦ -((A₀ + A₁ y) m + φ y + β)) =
        fun y ↦ -((A₁.flip m + φ) y + (A₀ m + β)) :=
      congrArg (Neg.neg ∘ ·) (affineMean_eq m A₀ A₁ φ β)
    rw [hceq]
    exact (((A₁.flip m + φ).contDiff.contDiffAt).add contDiffAt_const).neg
  have hd_cd : ContDiffAt ℝ 1 (fun y ↦ (A₀ + A₁ y) w) x := by
    rw [affineSlope_eq]
    exact contDiffAt_const.add (A₁.flip w).contDiff.contDiffAt
  exact hc.div hd_cd hd

private theorem singleRay_eventuallyEq
    (k : ℝ) (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) {x : X}
    (hm : (A₀ + A₁ x) m + φ x + β < 0) (hd : 0 < (A₀ + A₁ x) w) :
    (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (rayRadius (fun z ↦ (A₀ + A₁ y) z + φ y + β) m w)) =ᶠ[𝓝 x]
    (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (ENNReal.ofReal (-((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w))) := by
  have hev_m : ∀ᶠ y in 𝓝 x, (A₀ + A₁ y) m + φ y + β < 0 :=
    (continuousAt_affineMean m A₀ A₁ φ β x).eventually (gt_mem_nhds hm)
  have hev_d : ∀ᶠ y in 𝓝 x, 0 < (A₀ + A₁ y) w :=
    (continuousAt_affineSlope w A₀ A₁ x).eventually (lt_mem_nhds hd)
  filter_upwards [hev_m, hev_d] with y hym hyd
  rw [rayRadius_affine_pos m w A₀ A₁ φ β hym hyd]

/-- **Strict Fréchet differentiability and explicit gradient of a single affine-ray chi
probability** at `x` where the mean constraint is strictly feasible
(`(A₀ + A₁ x) m + φ x + β < 0`) and the ray direction has positive slope (`0 < (A₀ + A₁ x) w`).
-/
theorem hasStrictFDerivAt_extendedCdf_chiMeasure_rayRadius_affine
    {k : ℝ} (hk : 0 < k) (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) {x : X}
    (hm : (A₀ + A₁ x) m + φ x + β < 0) (hd : 0 < (A₀ + A₁ x) w) :
    HasStrictFDerivAt
      (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
        (rayRadius (fun z ↦ (A₀ + A₁ y) z + φ y + β) m w))
      (chiRayFDeriv k m w A₀ A₁ φ β x) x := by
  let ψ : ℝ → ℝ := fun t ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (ENNReal.ofReal t)
  let ratio : X → ℝ := fun y ↦ -((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w
  have hr_pos : 0 < ratio x := div_pos (neg_pos.2 hm) hd
  have hcd_comp : ContDiffAt ℝ 1 (fun y ↦ ψ (ratio y)) x :=
    (contDiffAt_extendedCdf_chiMeasure hk hr_pos).comp x
      (contDiffAt_chiRayRatio m w A₀ A₁ φ β hd.ne')
  have hf_comp : HasFDerivAt (fun y ↦ ψ (ratio y)) (chiRayFDeriv k m w A₀ A₁ φ β x) x := by
    have houter := (hasDerivAt_extendedCdf_chiMeasure hk hr_pos).hasFDerivAt
    have hinner := hasFDerivAt_chiRayRatio m w A₀ A₁ φ β hd.ne'
    change HasFDerivAt (ψ ∘ ratio) (chiRayFDeriv k m w A₀ A₁ φ β x) x
    convert HasFDerivAt.comp x houter hinner using 1
    ext h
    simp only [chiRayFDeriv, smul_apply, sub_apply, neg_apply, add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ratio]
    ring
  exact (hcd_comp.hasStrictFDerivAt hf_comp one_ne_zero).congr_of_eventuallyEq
    (singleRay_eventuallyEq k m w A₀ A₁ φ β hm hd).symm

/-- `C¹` regularity of a single affine-ray chi probability at `(m, w)`. -/
@[fun_prop]
theorem contDiffAt_extendedCdf_chiMeasure_rayRadius_affine
    {k : ℝ} (hk : 0 < k) (m w : E) (A₀ : StrongDual ℝ E) (A₁ : X →L[ℝ] StrongDual ℝ E)
    (φ : StrongDual ℝ X) (β : ℝ) {x : X}
    (hm : (A₀ + A₁ x) m + φ x + β < 0) (hd : 0 < (A₀ + A₁ x) w) :
    ContDiffAt ℝ 1
      (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
        (rayRadius (fun z ↦ (A₀ + A₁ y) z + φ y + β) m w)) x := by
  let ψ : ℝ → ℝ := fun t ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (ENNReal.ofReal t)
  let ratio : X → ℝ := fun y ↦ -((A₀ + A₁ y) m + φ y + β) / (A₀ + A₁ y) w
  have hr_pos : 0 < ratio x := div_pos (neg_pos.2 hm) hd
  have hcd_comp : ContDiffAt ℝ 1 (fun y ↦ ψ (ratio y)) x :=
    (contDiffAt_extendedCdf_chiMeasure hk hr_pos).comp x
      (contDiffAt_chiRayRatio m w A₀ A₁ φ β hd.ne')
  exact hcd_comp.congr_of_eventuallyEq (singleRay_eventuallyEq k m w A₀ A₁ φ β hm hd)

end SingleRayAffine

section FiniteSampleEstimator

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite-sample SRD estimator `(1 / N) * ∑ i : Fin N, extendedCdf (chiMeasure k 1)
(rayRadius gMax(x) m (L (v i)))` for a finite family of affine-in-uncertainty constraints
`g j x z = (A₀ j + A₁ j x) z + φ j x + β j`. -/
@[expose]
def srdAffineEstimator {J : Type*} [Fintype J] [Nonempty J] {N : ℕ}
    (k : ℝ) (m : E) (L : F →L[ℝ] E) (v : Fin N → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (A₀ j + A₁ j x) z + φ j x + β j) m (L (v i)))

/-- Explicit finite-sample SRD derivative when each ray `v i` is either strictly unbounded
(`(A₀ j + A₁ j x) (L (v i)) < 0` for all `j`) or has an active constraint `j0 i`. -/
@[expose]
def srdAffineEstimatorFDeriv {J : Type*} {N : ℕ}
    (k : ℝ) (m : E) (L : F →L[ℝ] E) (v : Fin N → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (jActive : Fin N → Option J) (x : X) : StrongDual ℝ X :=
  (N : ℝ)⁻¹ • ∑ i : Fin N,
    match jActive i with
    | none => 0
    | some j => chiRayFDeriv k m (L (v i)) (A₀ j) (A₁ j) (φ j) (β j) x

/-- Evaluation of `srdAffineEstimatorFDeriv` at `0` samples yields `0`. -/
@[simp]
theorem srdAffineEstimatorFDeriv_zero_samples {J : Type*}
    (k : ℝ) (m : E) (L : F →L[ℝ] E) (v : Fin 0 → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (jActive : Fin 0 → Option J) (x : X) :
    srdAffineEstimatorFDeriv k m L v A₀ A₁ φ β jActive x = 0 := by
  simp [srdAffineEstimatorFDeriv]

/-- Evaluation of `srdAffineEstimator` at `0` samples yields `0`. -/
@[simp]
theorem srdAffineEstimator_zero_samples {J : Type*} [Fintype J] [Nonempty J]
    (k : ℝ) (m : E) (L : F →L[ℝ] E) (v : Fin 0 → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (x : X) :
    srdAffineEstimator k m L v A₀ A₁ φ β x = 0 := by
  simp [srdAffineEstimator]

private lemma eventually_affineMean_lt {J : Type*} [Finite J]
    (m : E) (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) {x : X}
    (hm : ∀ j : J, (A₀ j + A₁ j x) m + φ j x + β j < 0) :
    ∀ᶠ y in 𝓝 x, ∀ j : J, (A₀ j + A₁ j y) m + φ j y + β j < 0 := by
  rw [eventually_all]
  exact fun j ↦ (continuousAt_affineMean m (A₀ j) (A₁ j) (φ j) (β j) x).eventually
    (gt_mem_nhds (hm j))

private theorem srdAffineEstimator_term_none_eventuallyEq
    {J : Type*} [Fintype J] [Nonempty J]
    {k : ℝ} (hk : 0 < k) (m w : E)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) {x : X}
    (hm : ∀ j : J, (A₀ j + A₁ j x) m + φ j x + β j < 0)
    (hneg : ∀ j : J, (A₀ j + A₁ j x) w < 0) :
    (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (A₀ j + A₁ j y) z + φ j y + β j) m w)) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk.le one_pos
  have hd_ev : ∀ᶠ y in 𝓝 x, ∀ j : J, (A₀ j + A₁ j y) w < 0 := by
    rw [eventually_all]
    exact fun j ↦ (continuousAt_affineSlope w (A₀ j) (A₁ j) x).eventually (gt_mem_nhds (hneg j))
  filter_upwards [eventually_affineMean_lt m A₀ A₁ φ β hm, hd_ev] with y hym hyd
  have hsup := rayRadius_sup'_eq_iInf
    (fun j ↦ convexOn_affine (A₀ j) (A₁ j) (φ j) (β j) y) (fun j ↦ (hym j).le) w
  have hall_top : ∀ j : J,
      rayRadius (fun z ↦ (A₀ j + A₁ j y) z + φ j y + β j) m w = ⊤ :=
    fun j ↦ rayRadius_affine_nonpos m w (A₀ j) (A₁ j) (φ j) (β j) (hym j) (not_lt.2 (hyd j).le)
  simp only [hsup, hall_top, iInf_const, extendedCdf_top]

private theorem srdAffineEstimator_term_some_eventuallyEq
    {J : Type*} [Fintype J] [Nonempty J]
    (k : ℝ) (m w : E) (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (j0 : J) {x : X}
    (hm : ∀ j : J, (A₀ j + A₁ j x) m + φ j x + β j < 0)
    (hd0 : 0 < (A₀ j0 + A₁ j0 x) w)
    (hstrict : ∀ j : J, j ≠ j0 → 0 < (A₀ j + A₁ j x) w →
      -((A₀ j0 + A₁ j0 x) m + φ j0 x + β j0) / (A₀ j0 + A₁ j0 x) w <
        -((A₀ j + A₁ j x) m + φ j x + β j) / (A₀ j + A₁ j x) w) :
    (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (A₀ j + A₁ j y) z + φ j y + β j) m w)) =ᶠ[𝓝 x]
    (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
      (rayRadius (fun z ↦ (A₀ j0 + A₁ j0 y) z + φ j0 y + β j0) m w)) := by
  have hm_ev := eventually_affineMean_lt m A₀ A₁ φ β hm
  -- Step 1: Bound the minimizing ray ratio near `x` by `R > 0`.
  set R : ℝ := -((A₀ j0 + A₁ j0 x) m + φ j0 x + β j0) / (A₀ j0 + A₁ j0 x) w + 1
  have hR0 : 0 < R :=
    add_pos_of_nonneg_of_pos (div_nonneg (neg_nonneg.2 (hm j0).le) hd0.le) one_pos
  have hc0_cont := (continuousAt_affineMean m (A₀ j0) (A₁ j0) (φ j0) (β j0) x).neg
  have hd0_cont := continuousAt_affineSlope w (A₀ j0) (A₁ j0) x
  have hratio0_cont : ContinuousAt (fun y ↦
      -((A₀ j0 + A₁ j0 y) m + φ j0 y + β j0) / (A₀ j0 + A₁ j0 y) w) x :=
    hc0_cont.div hd0_cont hd0.ne'
  have hd0_ev : ∀ᶠ y in 𝓝 x, 0 < (A₀ j0 + A₁ j0 y) w := hd0_cont.eventually (lt_mem_nhds hd0)
  have hltR_ev : ∀ᶠ y in 𝓝 x,
      -((A₀ j0 + A₁ j0 y) m + φ j0 y + β j0) / (A₀ j0 + A₁ j0 y) w < R :=
    hratio0_cont.eventually (gt_mem_nhds (lt_add_one _))
  -- Step 2: Every other constraint `j ≠ j0` maintains a strictly larger ray radius near `x`.
  have hother_ev : ∀ j : J, j ≠ j0 → ∀ᶠ y in 𝓝 x,
      rayRadius (fun z ↦ (A₀ j0 + A₁ j0 y) z + φ j0 y + β j0) m w ≤
        rayRadius (fun z ↦ (A₀ j + A₁ j y) z + φ j y + β j) m w := by
    intro j hjne
    have hd_cont := continuousAt_affineSlope w (A₀ j) (A₁ j) x
    have hc_cont := (continuousAt_affineMean m (A₀ j) (A₁ j) (φ j) (β j) x).neg
    by_cases hdj : 0 < (A₀ j + A₁ j x) w
    · have hratio_cont : ContinuousAt (fun y ↦
          -((A₀ j + A₁ j y) m + φ j y + β j) / (A₀ j + A₁ j y) w) x :=
        hc_cont.div hd_cont hdj.ne'
      have hdiff_ev : ∀ᶠ y in 𝓝 x,
          -((A₀ j0 + A₁ j0 y) m + φ j0 y + β j0) / (A₀ j0 + A₁ j0 y) w <
            -((A₀ j + A₁ j y) m + φ j y + β j) / (A₀ j + A₁ j y) w :=
        ((hratio_cont.sub hratio0_cont).eventually
          (lt_mem_nhds (sub_pos.2 (hstrict j hjne hdj)))).mono fun y hy ↦ sub_pos.1 hy
      have hdj_ev : ∀ᶠ y in 𝓝 x, 0 < (A₀ j + A₁ j y) w := hd_cont.eventually (lt_mem_nhds hdj)
      filter_upwards [hm_ev, hd0_ev, hdj_ev, hdiff_ev] with y hym hyd0 hydj hdiff
      rw [rayRadius_affine_pos m w (A₀ j0) (A₁ j0) (φ j0) (β j0) (hym j0) hyd0,
        rayRadius_affine_pos m w (A₀ j) (A₁ j) (φ j) (β j) (hym j) hydj]
      exact ENNReal.ofReal_le_ofReal hdiff.le
    · have hdj_le : (A₀ j + A₁ j x) w ≤ 0 := not_lt.1 hdj
      set cj0 : ℝ := -((A₀ j + A₁ j x) m + φ j x + β j)
      have hcj0 : 0 < cj0 := neg_pos.2 (hm j)
      have hc_ev : ∀ᶠ y in 𝓝 x, cj0 / 2 < -((A₀ j + A₁ j y) m + φ j y + β j) :=
        hc_cont.eventually (lt_mem_nhds (half_lt_self hcj0))
      have hd_ev : ∀ᶠ y in 𝓝 x, (A₀ j + A₁ j y) w < (cj0 / 2) / R :=
        hd_cont.eventually (gt_mem_nhds (hdj_le.trans_lt (div_pos (half_pos hcj0) hR0)))
      filter_upwards [hm_ev, hd0_ev, hltR_ev, hc_ev, hd_ev] with y hym hyd0 hltR hcy hdy
      rw [rayRadius_affine_pos m w (A₀ j0) (A₁ j0) (φ j0) (β j0) (hym j0) hyd0]
      by_cases hydj : 0 < (A₀ j + A₁ j y) w
      · rw [rayRadius_affine_pos m w (A₀ j) (A₁ j) (φ j) (β j) (hym j) hydj]
        refine ENNReal.ofReal_le_ofReal (hltR.le.trans ((le_div_iff₀ hydj).2 ?_))
        have hmul : R * (A₀ j + A₁ j y) w < R * ((cj0 / 2) / R) :=
          mul_lt_mul_of_pos_left hdy hR0
        have hRne : R * ((cj0 / 2) / R) = cj0 / 2 := mul_div_cancel₀ _ hR0.ne'
        linarith
      · rw [rayRadius_affine_nonpos m w (A₀ j) (A₁ j) (φ j) (β j) (hym j) hydj]
        exact le_top
  -- Step 3: Conclude that `j0` attains the infimum ray radius identically on a neighborhood.
  have hall_other_ev : ∀ᶠ y in 𝓝 x, ∀ j : J,
      rayRadius (fun z ↦ (A₀ j0 + A₁ j0 y) z + φ j0 y + β j0) m w ≤
        rayRadius (fun z ↦ (A₀ j + A₁ j y) z + φ j y + β j) m w := by
    rw [eventually_all]
    intro j
    by_cases hj : j = j0
    · subst hj; exact Eventually.of_forall fun _ ↦ le_rfl
    · exact hother_ev j hj
  filter_upwards [hm_ev, hall_other_ev] with y hym hle
  have hsup := rayRadius_sup'_eq_iInf
    (fun j ↦ convexOn_affine (A₀ j) (A₁ j) (φ j) (β j) y) (fun j ↦ (hym j).le) w
  rw [hsup, le_antisymm (iInf_le _ j0) (le_iInf hle)]

/-- **Strict Fréchet differentiability of the finite-sample SRD estimator**: at `x` with strict
mean feasibility (`∀ j, (A₀ j + A₁ j x) m + φ j x + β j < 0`), if each sample `i : Fin N`
either has strictly negative slopes `(A₀ j + A₁ j x) (L (v i)) < 0` for all `j` (`jActive i =
none`) or has a unique strictly minimal ray radius at `j` (`jActive i = some j`), then
`srdAffineEstimator` has strict Fréchet derivative `srdAffineEstimatorFDeriv`. -/
theorem hasStrictFDerivAt_srdAffineEstimator {J : Type*} [Fintype J] [Nonempty J] {N : ℕ}
    {k : ℝ} (hk : 0 < k) (m : E) (L : F →L[ℝ] E) (v : Fin N → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (jActive : Fin N → Option J) {x : X}
    (hm : ∀ j : J, (A₀ j + A₁ j x) m + φ j x + β j < 0)
    (hact : ∀ i : Fin N, match jActive i with
      | none => ∀ j : J, (A₀ j + A₁ j x) (L (v i)) < 0
      | some j0 => 0 < (A₀ j0 + A₁ j0 x) (L (v i)) ∧
          ∀ j : J, j ≠ j0 → 0 < (A₀ j + A₁ j x) (L (v i)) →
            -((A₀ j0 + A₁ j0 x) m + φ j0 x + β j0) / (A₀ j0 + A₁ j0 x) (L (v i)) <
              -((A₀ j + A₁ j x) m + φ j x + β j) / (A₀ j + A₁ j x) (L (v i))) :
    HasStrictFDerivAt (srdAffineEstimator k m L v A₀ A₁ φ β)
      (srdAffineEstimatorFDeriv k m L v A₀ A₁ φ β jActive x) x := by
  have hterm : ∀ i : Fin N,
      HasStrictFDerivAt
        (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
          (rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
            (A₀ j + A₁ j y) z + φ j y + β j) m (L (v i))))
        (match jActive i with
          | none => 0
          | some j => chiRayFDeriv k m (L (v i)) (A₀ j) (A₁ j) (φ j) (β j) x) x := by
    intro i
    have hi := hact i
    cases hji : jActive i with
    | none =>
      rw [hji] at hi
      exact (hasStrictFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
        (srdAffineEstimator_term_none_eventuallyEq hk m (L (v i)) A₀ A₁ φ β hm hi).symm
    | some j0 =>
      rw [hji] at hi
      exact (hasStrictFDerivAt_extendedCdf_chiMeasure_rayRadius_affine hk m (L (v i))
        (A₀ j0) (A₁ j0) (φ j0) (β j0) (hm j0) hi.1).congr_of_eventuallyEq
        (srdAffineEstimator_term_some_eventuallyEq k m (L (v i)) A₀ A₁ φ β j0 hm hi.1 hi.2).symm
  exact (HasStrictFDerivAt.fun_sum fun i _ ↦ hterm i).const_smul (N : ℝ)⁻¹

/-- Corollary: under the same non-tie strict-feasibility hypotheses, `srdAffineEstimator` is
`C¹` at `x`. -/
theorem contDiffAt_srdAffineEstimator {J : Type*} [Fintype J] [Nonempty J] {N : ℕ}
    {k : ℝ} (hk : 0 < k) (m : E) (L : F →L[ℝ] E) (v : Fin N → F)
    (A₀ : J → StrongDual ℝ E) (A₁ : J → X →L[ℝ] StrongDual ℝ E)
    (φ : J → StrongDual ℝ X) (β : J → ℝ) (jActive : Fin N → Option J) {x : X}
    (hm : ∀ j : J, (A₀ j + A₁ j x) m + φ j x + β j < 0)
    (hact : ∀ i : Fin N, match jActive i with
      | none => ∀ j : J, (A₀ j + A₁ j x) (L (v i)) < 0
      | some j0 => 0 < (A₀ j0 + A₁ j0 x) (L (v i)) ∧
          ∀ j : J, j ≠ j0 → 0 < (A₀ j + A₁ j x) (L (v i)) →
            -((A₀ j0 + A₁ j0 x) m + φ j0 x + β j0) / (A₀ j0 + A₁ j0 x) (L (v i)) <
              -((A₀ j + A₁ j x) m + φ j x + β j) / (A₀ j + A₁ j x) (L (v i))) :
    ContDiffAt ℝ 1 (srdAffineEstimator k m L v A₀ A₁ φ β) x := by
  have hterm : ∀ i : Fin N,
      ContDiffAt ℝ 1
        (fun y ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1)
          (rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
            (A₀ j + A₁ j y) z + φ j y + β j) m (L (v i)))) x := by
    intro i
    have hi := hact i
    cases hji : jActive i with
    | none =>
      rw [hji] at hi
      exact contDiffAt_const.congr_of_eventuallyEq
        (srdAffineEstimator_term_none_eventuallyEq hk m (L (v i)) A₀ A₁ φ β hm hi)
    | some j0 =>
      rw [hji] at hi
      exact (contDiffAt_extendedCdf_chiMeasure_rayRadius_affine hk m (L (v i))
        (A₀ j0) (A₁ j0) (φ j0) (β j0) (hm j0) hi.1).congr_of_eventuallyEq
        (srdAffineEstimator_term_some_eventuallyEq k m (L (v i)) A₀ A₁ φ β j0 hm hi.1 hi.2)
  exact (ContDiffAt.sum fun i _ ↦ hterm i).const_smul (N : ℝ)⁻¹

end FiniteSampleEstimator

end SRDDifferentiability

/-! ### 2. Prékopa–Leindler Convexity and Weak Sequential Upper Semicontinuity -/

section PrekopaWeakSemicontinuity

/-- The standard 1D Gaussian `gaussianReal 0 1` satisfies the Prékopa–Leindler property at every
weight `0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_gaussianReal_std {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (gaussianReal 0 1).HasPrekopaLeindler θ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  refine (TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁).withDensity hθ₀ hθ₁
    (measurable_gaussianPDF _ _) ?_
  have hfac : (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
      (fun _ : ℝ ↦ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))) *
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    ext x
    simp only [Pi.mul_apply, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring_nf
  rw [hfac]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

/-- Every standard Gaussian `stdGaussian E` on a finite-dimensional real inner product space `E`
satisfies the Prékopa–Leindler property at every weight `0 ≤ θ ≤ 1`. -/
private theorem hasPrekopaLeindler_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (stdGaussian E).HasPrekopaLeindler θ := by
  let b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  refine (Measure.HasPrekopaLeindler.pi fun _ ↦ hasPrekopaLeindler_gaussianReal_std hθ₀ hθ₁).map
    (fun x ↦ ∑ i, x i • b i)
    ((by fun_prop : Measurable fun x : Fin (Module.finrank ℝ E) → ℝ ↦
      ∑ i, x i • b i).measurePreserving _)
    fun x y ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-- Every multivariate Gaussian `multivariateGaussian m S` satisfies the Prékopa–Leindler
property at every weight `0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (multivariateGaussian m S).HasPrekopaLeindler θ := by
  rw [multivariateGaussian]
  have hmeas : Measurable fun x : EuclideanSpace ℝ ι ↦
      m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x :=
    (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous).measurable
  refine (hasPrekopaLeindler_stdGaussian (EuclideanSpace ℝ ι) hθ₀ hθ₁).map
    (fun x ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)
    (hmeas.measurePreserving _) fun x y ↦ ?_
  simp only [map_add, map_smul]
  have hm_eq : m = (1 - θ) • m + θ • m := by
    rw [← add_smul, sub_add_cancel, one_smul]
  conv_lhs => rw [hm_eq]
  module

/-- **Prékopa–Leindler convexity of chance constraints**: if `ν` is a finite measure on `Y` having
the Prékopa–Leindler property at all weights `0 ≤ θ ≤ 1`, and `G : X × Y → ℝ` is measurable and
jointly convex on `X × Y`, then for every probability threshold `p : ℝ`,
`{x : X | p ≤ ν.real {y : Y | G (x, y) ≤ 0}}` is convex. -/
theorem convex_setOf_chanceConstraint_of_hasLaw
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
    [AddCommGroup Y] [Module ℝ Y] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν]
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {G : X × Y → ℝ} (hG_meas : Measurable G) (hG_conv : ConvexOn ℝ univ G) (p : ℝ) :
    Convex ℝ {x : X | p ≤ ν.real {y : Y | G (x, y) ≤ 0}} := by
  by_cases hp : p ≤ 0
  · have huniv : {x : X | p ≤ ν.real {y : Y | G (x, y) ≤ 0}} = Set.univ := by
      ext x
      simp [hp.trans measureReal_nonneg]
    rw [huniv]
    exact convex_univ
  · push Not at hp
    let s : Set (X × Y) := {q : X × Y | G q ≤ 0}
    have hs_meas : MeasurableSet s := measurableSet_le hG_meas measurable_const
    have hs_conv : Convex ℝ s := by simpa [s] using hG_conv.convex_le 0
    have hlc : TauCeti.LogConcave fun x ↦ ν (Prod.mk x ⁻¹' s) :=
      hs_conv.logConcave_measure_preimage_prodMk hν hs_meas
    have heq : {x : X | p ≤ ν.real {y : Y | G (x, y) ≤ 0}} =
        {x : X | ENNReal.ofReal p ≤ ν (Prod.mk x ⁻¹' s)} := by
      ext x
      simp only [mem_ofPred_eq, measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).symm
    rw [heq]
    exact hlc.convex_ge (ENNReal.ofReal p)

/-- Specialization of `convex_setOf_chanceConstraint_of_hasLaw` to multivariate Gaussians
`multivariateGaussian m S`. -/
theorem convex_setOf_multivariateGaussian_chanceConstraint
    {X : Type*} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {G : X × EuclideanSpace ℝ ι → ℝ} (hG_meas : Measurable G) (hG_conv : ConvexOn ℝ univ G)
    (p : ℝ) :
    Convex ℝ {x : X | p ≤ (multivariateGaussian m S).real {y | G (x, y) ≤ 0}} :=
  convex_setOf_chanceConstraint_of_hasLaw
    (fun _ h0 h1 ↦ hasPrekopaLeindler_multivariateGaussian m S h0 h1) hG_meas hG_conv p

/-- **Reverse-Fatou upper semicontinuity of chance probabilities**: for a finite measure `ν`,
measurable constraint levels `{y | G (u n) y ≤ 0}` and `{y | G x y ≤ 0}`, if for `ν`-a.e. `y`
we have `(G x y : EReal) ≤ liminf (fun n ↦ (G (u n) y : EReal)) atTop`, then
`limsup (fun n ↦ ν.real {y | G (u n) y ≤ 0}) atTop ≤ ν.real {y | G x y ≤ 0}`. -/
theorem limsup_measureReal_le_of_ae_liminf_le
    {X Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    (G : X → Y → ℝ) {u : ℕ → X} {x : X}
    (hmeas_n : ∀ n : ℕ, MeasurableSet {y : Y | G (u n) y ≤ 0})
    (hmeas_x : MeasurableSet {y : Y | G x y ≤ 0})
    (hliminf : ∀ᵐ y ∂ν, (G x y : EReal) ≤ liminf (fun n ↦ (G (u n) y : EReal)) atTop) :
    limsup (fun n ↦ ν.real {y : Y | G (u n) y ≤ 0}) atTop ≤ ν.real {y : Y | G x y ≤ 0} := by
  let f : ℕ → Y → ℝ≥0∞ := fun n ↦ ({y : Y | G (u n) y ≤ 0}).indicator 1
  let fx : Y → ℝ≥0∞ := ({y : Y | G x y ≤ 0}).indicator 1
  have hbound : ∀ n : ℕ, ∀ᵐ y ∂ν, f n y ≤ (1 : ℝ≥0∞) := fun n ↦
    Eventually.of_forall fun y ↦ by by_cases hy : y ∈ {y : Y | G (u n) y ≤ 0} <;> simp [f, hy]
  have hfatou := limsup_lintegral_le (μ := ν) (fun _ : Y ↦ (1 : ℝ≥0∞))
    (fun n ↦ measurable_one.indicator (hmeas_n n)) hbound (by simp [measure_ne_top])
  have hae_le : ∀ᵐ y ∂ν, limsup (fun n ↦ f n y) atTop ≤ fx y := by
    filter_upwards [hliminf] with y hy
    by_cases hyx : G x y ≤ 0
    · simp only [fx, mem_ofPred_eq, hyx, indicator_of_mem, Pi.one_apply]
      exact limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ (Eventually.of_forall fun n ↦ by
        by_cases hyn : G (u n) y ≤ 0 <;> simp [f, hyn])
    · push Not at hyx
      have hlt : (0 : EReal) < liminf (fun n ↦ (G (u n) y : EReal)) atTop :=
        (EReal.coe_pos.2 hyx).trans_le hy
      have hev_zero : ∀ᶠ n in atTop, f n y = 0 := by
        filter_upwards [(eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ EReal.coe_pos.1 hn] with
          n hn
        simp [f, not_le.2 hn]
      have hlim0 : limsup (fun n ↦ f n y) atTop = 0 :=
        le_antisymm (limsup_le_of_le (by isBoundedDefault) (hev_zero.mono fun n hn ↦ hn.le))
          bot_le
      simp [fx, not_le.2 hyx, hlim0]
  have hlint : limsup (fun n ↦ ∫⁻ y, f n y ∂ν) atTop ≤ ∫⁻ y, fx y ∂ν :=
    hfatou.trans (lintegral_mono_ae hae_le)
  have hmeas_eq : ∀ n : ℕ, ∫⁻ y, f n y ∂ν = ν {y : Y | G (u n) y ≤ 0} := fun n ↦
    lintegral_indicator_one (hmeas_n n)
  have hmeas_x_eq : ∫⁻ y, fx y ∂ν = ν {y : Y | G x y ≤ 0} := lintegral_indicator_one hmeas_x
  simp_rw [hmeas_eq, hmeas_x_eq] at hlint
  by_contra hnot
  push Not at hnot
  have hbd_real : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ ν.real {y : Y | G (u n) y ≤ 0}) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  obtain ⟨c, hcx, hclim⟩ := exists_between hnot
  have hfreq_enn : ∃ᶠ n in atTop, ENNReal.ofReal c ≤ ν {y : Y | G (u n) y ≤ 0} :=
    (frequently_lt_of_lt_limsup hbd_real hclim).mono fun n hn ↦
      ((ENNReal.ofReal_lt_iff_lt_toReal (measureReal_nonneg.trans_lt hcx).le
        (measure_ne_top ν _)).2 hn).le
  have henn_le : ENNReal.ofReal c ≤ limsup (fun n ↦ ν {y : Y | G (u n) y ≤ 0}) atTop :=
    le_limsup_of_frequently_le hfreq_enn (by isBoundedDefault)
  have hle_x : c ≤ ν.real {y : Y | G x y ≤ 0} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).1 (henn_le.trans hlint)
  linarith

/-- **Banach–Mazur weak sequential lower semicontinuity** of a convex norm-continuous real
function on a normed space: if `f : X → ℝ` is convex and continuous, and `u n → x` weakly
(`Tendsto (toWeakSpace ℝ X ∘ u) atTop (𝓝 (toWeakSpace ℝ X x))`), then
`(∀ b < f x, ∀ᶠ n, b < f (u n))` and `(f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop`.
-/
theorem weaklySeqLowerSemicontinuous_of_convex_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    (∀ b : ℝ, b < f x → ∀ᶠ n in atTop, b < f (u n)) ∧
      (f x : EReal) ≤ liminf (fun n ↦ (f (u n) : EReal)) atTop := by
  have hlsc : LowerSemicontinuous fun w : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm w) :=
    QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm hf_conv.quasiconvexOn
      hf_cont.lowerSemicontinuous
  have hev : ∀ b : ℝ, b < f x → ∀ᶠ n in atTop, b < f (u n) := fun b hb ↦ by
    have hnhds := hlsc (toWeakSpace ℝ X x) b (by simpa using hb)
    simpa only [LinearEquiv.symm_apply_apply] using hu.eventually hnhds
  refine ⟨hev, ?_⟩
  rw [le_liminf_iff]
  intro y hy
  induction y with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_lt_of_ge le_top hy)
  | coe b => exact (hev b (EReal.coe_lt_coe_iff.1 hy)).mono fun _ hn ↦ EReal.coe_lt_coe_iff.2 hn

/-- **Upper semicontinuity of convex chance probabilities along weakly convergent sequences**: if
`G : X → Y → ℝ` is continuous and convex in `x` for `ν`-almost every `y`, measurable in `y` for
each `x`, and `u n → x` weakly in `X`, then
`limsup (fun n ↦ ν.real {y | G (u n) y ≤ 0}) atTop ≤ ν.real {y | G x y ≤ 0}`. -/
theorem limsup_chanceConstraint_le_of_weak_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] (G : X → Y → ℝ)
    (hG_meas : ∀ z : X, MeasurableSet {y : Y | G z y ≤ 0})
    (hG_conv : ∀ᵐ y ∂ν, ConvexOn ℝ univ (fun z ↦ G z y))
    (hG_cont : ∀ᵐ y ∂ν, Continuous (fun z ↦ G z y))
    {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    limsup (fun n ↦ ν.real {y : Y | G (u n) y ≤ 0}) atTop ≤ ν.real {y : Y | G x y ≤ 0} := by
  refine limsup_measureReal_le_of_ae_liminf_le G (fun n ↦ hG_meas (u n)) (hG_meas x) ?_
  filter_upwards [hG_conv, hG_cont] with y hy_conv hy_cont
  exact (weaklySeqLowerSemicontinuous_of_convex_continuous hy_conv hy_cont hu).2

/-- **Weak sequential closedness of convex chance constraints**: if `u n → x` weakly in `X` and
each `u n` satisfies `p ≤ ν.real {y | G (u n) y ≤ 0}`, then so does `x`. -/
theorem mem_chanceConstraint_of_weak_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] (G : X → Y → ℝ)
    (hG_meas : ∀ z : X, MeasurableSet {y : Y | G z y ≤ 0})
    (hG_conv : ∀ᵐ y ∂ν, ConvexOn ℝ univ (fun z ↦ G z y))
    (hG_cont : ∀ᵐ y ∂ν, Continuous (fun z ↦ G z y))
    {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    {p : ℝ} (hfeas : ∀ n : ℕ, p ≤ ν.real {y : Y | G (u n) y ≤ 0}) :
    p ≤ ν.real {y : Y | G x y ≤ 0} := by
  have hlimsup := limsup_chanceConstraint_le_of_weak_tendsto G hG_meas hG_conv hG_cont hu
  have hp_le : p ≤ limsup (fun n ↦ ν.real {y : Y | G (u n) y ≤ 0}) atTop := by
    have hbd : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ ν.real {y : Y | G (u n) y ≤ 0}) :=
      ⟨ν.real univ, eventually_atTop.mpr ⟨0, fun _ _ ↦
        measureReal_mono (subset_univ _) (measure_ne_top ν univ)⟩⟩
    exact le_limsup_of_frequently_le (Eventually.of_forall hfeas).frequently hbd
  exact hp_le.trans hlimsup

end PrekopaWeakSemicontinuity

/-! ### 3. Concrete Non-Vacuity and Sharpness Benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteBenchmarks

/-- On any normed space `E`, a centered ball constraint `z ↦ ‖z‖ - R` (`0 ≤ R`) has constant
ray radius `ENNReal.ofReal R` along every unit-sphere direction `v : sphere (0 : E) 1`. -/
theorem rayRadius_norm_le_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : sphere (0 : E) 1) :
    rayRadius (fun z : E ↦ ‖z‖ - R) 0 (v : E) = ENNReal.ofReal R := by
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  refine le_antisymm ?_ ?_
  · refine rayRadius_le_iff.2 fun r hr hle ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [zero_add, norm_smul, Real.norm_of_nonneg hr, hv, mul_one] at hle
    linarith
  · refine le_rayRadius hR ?_
    rw [zero_add, norm_smul, Real.norm_of_nonneg hR, hv, mul_one, sub_self]

/-- Zero-variance benchmark: for the centered disk of radius `R ≥ 0` in `EuclideanSpace ℝ (Fin 2)`,
the SRD variance of the spherical estimator under `stdGaussian` is identically `0`. -/
theorem variance_srd_centeredBall_eq_zero {R : ℝ} (hR : 0 ≤ R) :
    Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        extendedCdf (TauCeti.Probability.chiMeasure 2 1)
          (rayRadius (fun z ↦ ‖z‖ - R) 0 (v : EuclideanSpace ℝ (Fin 2)));
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))] = 0 := by
  have hfun : (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        extendedCdf (TauCeti.Probability.chiMeasure 2 1)
          (rayRadius (fun z ↦ ‖z‖ - R) 0 (v : EuclideanSpace ℝ (Fin 2)))) =
      fun _ ↦ extendedCdf (TauCeti.Probability.chiMeasure 2 1) (ENNReal.ofReal R) := by
    ext v
    rw [rayRadius_norm_le_eq hR v]
  rw [hfun, variance_srd_const_radius_eq_zero]

/-- Sharpness witness for `lt_zero_of_measureReal_sublevel_gt_half`: on `EuclideanSpace ℝ (Fin 2)`
under `stdGaussian`, the halfspace `f z = z 0` satisfies `f 0 = 0` and `(stdGaussian _).real
{z | f z ≤ 0} = 1 / 2`, showing strict inequality `1 / 2 < ...` cannot be weakened to `≤`. -/
theorem stdGaussian_halfspace_fin_two_eq_half :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 0} = 1 / 2 := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).toContinuousLinearMap
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have h := DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
    simp [ℓ] at h
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {z | ℓ (z - 0) ≤ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun y ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) - y) ⁻¹' A
  have hrefl : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) - y) =
      Neg.neg := by
    ext y; simp
  have hsym : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map Neg.neg =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    (isSphericallySymmetric_stdGaussian).map_neg_eq_self
  have hA_eq : A = {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 0} := by
    ext z; simp [A, ℓ]
  have hA_meas : MeasurableSet A :=
    (isClosed_Iic.preimage (ℓ.continuous.comp (continuous_id.sub continuous_const))).measurableSet
  have hB_meas : MeasurableSet B := hA_meas.preimage (continuous_const.sub continuous_id).measurable
  have hB_eq : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B =
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real A := by
    rw [measureReal_def]
    change ((stdGaussian (EuclideanSpace ℝ (Fin 2)))
      ((fun y ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) - y) ⁻¹' A)).toReal = _
    rw [hrefl, ← Measure.map_apply measurable_neg hA_meas, hsym, ← measureReal_def]
  have hAB_univ : A ∪ B = Set.univ := by
    ext z
    simp only [A, B, mem_union, mem_preimage, mem_ofPred_eq, mem_univ, iff_true, sub_zero,
      smul_zero, zero_sub, map_neg]
    exact (le_total (ℓ z) 0).imp id fun h ↦ by linarith
  have hAB_inter : A ∩ B = {z : EuclideanSpace ℝ (Fin 2) | ℓ (z - 0) = 0} := by
    ext z
    simp only [A, B, mem_inter_iff, mem_preimage, mem_ofPred_eq, sub_zero, smul_zero, zero_sub,
      map_neg, neg_nonpos]
    exact le_antisymm_iff.symm
  have hhyper : (stdGaussian (EuclideanSpace ℝ (Fin 2))) {z | ℓ (z - 0) = 0} = 0 := by
    have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 2 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) one_pos
    have hrad : stdGaussian (EuclideanSpace ℝ (Fin 2)) =
        ellipticalRadialLaw (0 : EuclideanSpace ℝ (Fin 2))
          (ContinuousLinearMap.id ℝ _) (TauCeti.Probability.chiMeasure 2 1) := by
      rw [stdGaussian_eq_sphericalRadialLaw, ellipticalRadialLaw_def]
      simp
    rw [hrad]
    exact ellipticalRadialLaw_hyperplane_eq_zero 0 (ContinuousLinearMap.id ℝ _)
      Function.surjective_id
      ((TauCeti.Probability.ae_pos_chiMeasure (by norm_num : (0 : ℝ) < 2)).mono fun _ h ↦ h.le)
      (by
        rw [TauCeti.Probability.chiMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 2)]
        simp)
      hℓ
  have hinter : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real (A ∩ B) = 0 := by
    rw [hAB_inter, measureReal_def, hhyper, ENNReal.toReal_zero]
  have hadd := measureReal_union_add_inter (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (s := A) (t := B) hB_meas
  rw [hAB_univ, hB_eq, hinter, add_zero, measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
  rw [← hA_eq]
  linarith

private lemma pair_linearIndependent_of_det_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₀ v₁ : V} (hli : LinearIndependent ℝ ![v₀, v₁])
    {a₀ a₁ b₀ b₁ : ℝ} (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0) :
    LinearIndependent ℝ ![a₀ • v₀ + a₁ • v₁, b₀ • v₀ + b₁ • v₁] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc idx
  have hsum : (c 0 * a₀ + c 1 * b₀) • v₀ + (c 0 * a₁ + c 1 * b₁) • v₁ = 0 := by
    have hc' : c 0 • (a₀ • v₀ + a₁ • v₁) + c 1 • (b₀ • v₀ + b₁ • v₁) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    calc (c 0 * a₀ + c 1 * b₀) • v₀ + (c 0 * a₁ + c 1 * b₁) • v₁
        = c 0 • (a₀ • v₀) + c 1 • (b₀ • v₀) + (c 0 • (a₁ • v₁) + c 1 • (b₁ • v₁)) := by
            rw [add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul]
      _ = c 0 • (a₀ • v₀ + a₁ • v₁) + c 1 • (b₀ • v₀ + b₁ • v₁) := by
            rw [smul_add, smul_add]; abel
      _ = 0 := hc'
  have h0 : c 0 * a₀ + c 1 * b₀ = 0 := by
    simpa [Fin.sum_univ_two] using hli ![c 0 * a₀ + c 1 * b₀, c 0 * a₁ + c 1 * b₁]
      (by simpa [Fin.sum_univ_two] using hsum) 0
  have h1 : c 0 * a₁ + c 1 * b₁ = 0 := by
    simpa [Fin.sum_univ_two] using hli ![c 0 * a₀ + c 1 * b₀, c 0 * a₁ + c 1 * b₁]
      (by simpa [Fin.sum_univ_two] using hsum) 1
  fin_cases idx
  · exact (mul_eq_zero.mp (show (a₀ * b₁ - a₁ * b₀) * c 0 = 0 by
      linear_combination b₁ * h0 - b₀ * h1)).resolve_left hdet
  · exact (mul_eq_zero.mp (show (a₀ * b₁ - a₁ * b₀) * c 1 = 0 by
      linear_combination a₀ * h1 - a₁ * h0)).resolve_left hdet

private lemma fin3_pair_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₀ v₁ : V} (hli : LinearIndependent ℝ ![v₀, v₁]) :
    ∀ i j : Fin 3, i ≠ j →
      LinearIndependent ℝ ![(![v₀, v₁, -(v₀ + v₁)] : Fin 3 → V) i,
        (![v₀, v₁, -(v₀ + v₁)] : Fin 3 → V) j] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := 1) (a₁ := 0) (b₀ := 0) (b₁ := 1)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := 1) (a₁ := 0) (b₀ := -1) (b₁ := -1)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp; abel
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := 0) (a₁ := 1) (b₀ := 1) (b₁ := 0)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp
  · exact absurd rfl hij
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := 0) (a₁ := 1) (b₀ := -1) (b₁ := -1)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp; abel
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := -1) (a₁ := -1) (b₀ := 1) (b₁ := 0)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp; abel
  · convert pair_linearIndependent_of_det_ne_zero hli (a₀ := -1) (a₁ := -1) (b₀ := 0) (b₁ := 1)
      (by norm_num) using 1
    ext k; fin_cases k <;> simp; abel
  · exact absurd rfl hij

/-- Non-vacuous Rank-2 CQ witness: the triangle defined by `z 0 ≤ 1`, `z 1 ≤ 1`, and
`-(z 0 + z 1) ≤ 1` in `EuclideanSpace ℝ (Fin 2)` satisfies strict feasibility at `0`, pairwise
linear independence of outward normals, `SatisfiesRank2CQ`, finite ray radius on all of
`sphere 0 1`, and hence almost surely a unique active constraint on `sphere 0 1`. -/
theorem triangle_satisfiesRank2CQ_fin_two :
    let e0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).toContinuousLinearMap
    let e1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).toContinuousLinearMap
    let ℓ : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := ![e0, e1, -(e0 + e1)]
    let b : Fin 3 → ℝ := fun _ ↦ -1
    (∀ z : EuclideanSpace ℝ (Fin 2),
      ℓ 0 z + b 0 = z 0 - 1 ∧ ℓ 1 z + b 1 = z 1 - 1 ∧ ℓ 2 z + b 2 = -(z 0 + z 1) - 1) ∧
    (∀ k : Fin 3, ℓ k 0 + b k < 0) ∧
    (∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![ℓ i, ℓ j]) ∧
    SatisfiesRank2CQ ℓ b ∧
    (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
        0 (v : EuclideanSpace ℝ (Fin 2)) < ⊤) ∧
    (∀ᵐ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)),
      ∃! j : Fin 3,
        rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
          0 (v : EuclideanSpace ℝ (Fin 2)) =
          rayRadius (fun z ↦ ℓ j z + b j) 0 (v : EuclideanSpace ℝ (Fin 2))) := by
  intro e0 e1 ℓ b
  have heq : ∀ z : EuclideanSpace ℝ (Fin 2),
      ℓ 0 z + b 0 = z 0 - 1 ∧ ℓ 1 z + b 1 = z 1 - 1 ∧ ℓ 2 z + b 2 = -(z 0 + z 1) - 1 := by
    intro z
    simp [ℓ, b, e0, e1, sub_eq_add_neg]
  have hli01 : LinearIndependent ℝ ![e0, e1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have h0 : c 0 = 0 := by
      have h0' := DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℝ))
      simpa [Fin.sum_univ_two, e0, e1] using h0'
    have h1 : c 1 = 0 := by
      have h1' := DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℝ))
      simpa [Fin.sum_univ_two, e0, e1] using h1'
    fin_cases idx
    · exact h0
    · exact h1
  have hm : ∀ k : Fin 3, ℓ k 0 + b k < 0 := fun k ↦ by simp [b]
  have hpair : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![ℓ i, ℓ j] :=
    fin3_pair_linearIndependent hli01
  have hcq : SatisfiesRank2CQ ℓ b := fun _ i j hij _ _ _ ↦ hpair i j hij
  have hfin : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
        0 (v : EuclideanSpace ℝ (Fin 2)) < ⊤ := by
    intro v
    have hv_ne : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro hv0
      have hnorm : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
      simp [hv0] at hnorm
    have hpos : ∃ k : Fin 3, 0 < ℓ k (v : EuclideanSpace ℝ (Fin 2)) := by
      by_contra hnone
      push Not at hnone
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := by simpa [ℓ, e0] using hnone 0
      have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := by simpa [ℓ, e1] using hnone 1
      have hv2 : -((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1) ≤ 0 := by
        simpa [ℓ, e0, e1] using hnone 2
      have hzero : (v : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i
        fin_cases i
        · change (v : EuclideanSpace ℝ (Fin 2)) 0 = 0; linarith
        · change (v : EuclideanSpace ℝ (Fin 2)) 1 = 0; linarith
      exact hv_ne hzero
    obtain ⟨k, hk⟩ := hpos
    have hsup := rayRadius_sup'_eq_iInf
      (g := fun j z ↦ ℓ j z + b j) (m := (0 : EuclideanSpace ℝ (Fin 2)))
      (fun j ↦ by simpa using convexOn_affine (ℓ j) (0 : ℝ →L[ℝ] _) (0 : StrongDual ℝ ℝ) (b j) 0)
      (fun j ↦ (hm j).le) (v : EuclideanSpace ℝ (Fin 2))
    rw [hsup]
    refine lt_of_le_of_lt (iInf_le _ k) ?_
    have hk' : rayRadius (fun z ↦ ℓ k z + b k) 0 (v : EuclideanSpace ℝ (Fin 2)) =
        ENNReal.ofReal (-(ℓ k 0 + b k) / ℓ k (v : EuclideanSpace ℝ (Fin 2))) := by
      have h := rayRadius_affine_eq (ℓ k).toLinearMap (b k) (m := 0) (by simpa using hm k)
        (v : EuclideanSpace ℝ (Fin 2))
      simpa [hk] using h
    rw [hk']
    exact ENNReal.ofReal_lt_top
  have hae := hcq.ae_unique_minimizer_rayRadius
    (L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Function.surjective_id hm
  simp only [ContinuousLinearMap.id_apply] at hae
  have hae_uncond : ∀ᵐ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)),
      ∃! j : Fin 3,
        rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
          0 (v : EuclideanSpace ℝ (Fin 2)) =
          rayRadius (fun z ↦ ℓ j z + b j) 0 (v : EuclideanSpace ℝ (Fin 2)) :=
    hae.mono fun v hv ↦ hv (hfin v)
  exact ⟨heq, hm, hpair, hcq, hfin, hae_uncond⟩

end ConcreteBenchmarks

end PaperLib.ProbabilityTheory
