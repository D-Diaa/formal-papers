/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Kolesnikov Hessian Contraction Principle

Reusable theory (under standard Lean axioms) for potentials with upper Hessian bounds and uniform
convexity lower bounds arising in optimal transport contraction estimates:

1. **Hessian-bounded and uniformly convex potentials**: universe-polymorphic predicates
   `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove` ($D^2 U \preceq K I$, normalized
   $\int \exp(-U) = 1$) and `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex`
   ($D^2 V \succeq L^{-2} I$, normalized $\int \exp(-V) = 1$), with projection, monotonicity,
   integrability, probability-measure, and constant-shift normalization lemmas.
2. **Lipschitz, quadratic Hessian, and dilation helpers**: universe-polymorphic lemmas for
   continuous affine compositions, gradient Lipschitz bounds from `D² φ`, quadratic Hessians,
   and Haar-density scaling under dilations.
3. **Gaussian scaling contraction**: unconditional verification on scaled quadratic Gaussian
   potentials via $\varphi(x) = \frac{1}{2} L \sqrt{K} \|x\|^2$.

## Main definitions

* `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex`: normalized $C^2$ potentials with
  quadratic Hessian upper bound $K$ and uniform convexity lower bound $L^{-2}$.

## Main results

* `PaperLib.Geometry.Convex.isDensityGradientBoundedAbove_iff`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.pos`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.contDiff`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.integral_exp_neg`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.hessian_le`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.mono`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.integrable_exp_neg`,
  `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove.isProbabilityMeasure_withDensity`,
  `PaperLib.Geometry.Convex.isDensityGradientBoundedAbove_add_log_integral`: characterization,
  projections, monotonicity, integrability, probability-measure property, and log-partition
  normalization for Hessian-bounded potentials.
* `PaperLib.Geometry.Convex.isPotentialUniformlyConvex_iff`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.pos`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.contDiff`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.integral_exp_neg`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.le_hessian`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.mono`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.integrable_exp_neg`,
  `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex.isProbabilityMeasure_withDensity`,
  `PaperLib.Geometry.Convex.isPotentialUniformlyConvex_add_log_integral`: characterization,
  projections, monotonicity, integrability, probability-measure property, and log-partition
  normalization for uniformly convex potentials.
* `PaperLib.Geometry.Convex.lipschitzWith_clm_comp`,
  `PaperLib.Geometry.Convex.lipschitzWith_gradient_of_norm_fderiv_le`,
  `PaperLib.Geometry.Convex.iteratedFDeriv_two_half_mul_norm_sq_add`,
  `PaperLib.Geometry.Convex.map_smul_withDensity_ofReal`: affine Lipschitz composition, Hessian
  to gradient Lipschitz transfer, quadratic Hessian formula, and Haar dilation pushforward.
* `PaperLib.Geometry.Convex.isDensityGradientBoundedAbove_gaussianQuad`,
  `PaperLib.Geometry.Convex.isPotentialUniformlyConvex_gaussianQuad`,
  `PaperLib.Geometry.Convex.gaussian_kolesnikov_contraction`,
  `PaperLib.Geometry.Convex.gaussian_kolesnikov_contraction_of_normalized`: unconditional
  Gaussian scaling contraction theorem.

## References

* A. V. Kolesnikov, *Mass transportation and contractions* (preprint, 2011), Theorem 2.2.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  ISBN 978-3-540-34513-8.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, ISBN 978-0-521-83378-3.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in
  Mathematics, Cambridge University Press, doi:10.1017/CBO9780511910135.

## Tags

convex potential, Hessian bound, uniform convexity, Gaussian measure, Lipschitz contraction
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Geometry.Convex

/-! ### Hessian-Bounded and Uniformly Convex Potentials -/

section ProbabilityDensity

private lemma isProbabilityMeasure_withDensity_of_integral_exp_neg {E : Type*} [MeasureSpace E]
    {W : E → ℝ} (hInt : ∫ x, Real.exp (-W x) = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-W x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact TauCeti.MeasureTheory.lintegral_ofReal_eq_one
    (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos (-W x)).le) hInt

private lemma integral_exp_neg_add_log_integral {E : Type*} [MeasureSpace E] {W : E → ℝ}
    (hZ : 0 < ∫ x, Real.exp (-W x)) :
    ∫ x, Real.exp (-(W x + Real.log (∫ y, Real.exp (-W y)))) = 1 := by
  set Z := ∫ y, Real.exp (-W y)
  have hscale : (fun x ↦ Real.exp (-(W x + Real.log Z))) = fun x ↦ Z⁻¹ * Real.exp (-W x) := by
    ext x
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ, mul_comm]
  rw [hscale, integral_const_mul, inv_mul_cancel₀ hZ.ne']

end ProbabilityDensity

section Potentials

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- A normalized `C^2` potential `U : E → ℝ` with parameter `K > 0` whose density `exp(-U)`
integrates to `1` and whose Hessian quadratic form is bounded above by `K`:
`iteratedFDeriv ℝ 2 U x ![v, v] ≤ K * ‖v‖ ^ 2`. -/
def IsDensityGradientBoundedAbove (U : E → ℝ) (K : ℝ) : Prop :=
  0 < K ∧
  ContDiff ℝ 2 U ∧
  (∫ x, Real.exp (-U x) = 1) ∧
  ∀ x v : E, iteratedFDeriv ℝ 2 U x ![v, v] ≤ K * ‖v‖ ^ 2

/-- Characterization of `PaperLib.Geometry.Convex.IsDensityGradientBoundedAbove`. -/
@[grind =]
theorem isDensityGradientBoundedAbove_iff (U : E → ℝ) (K : ℝ) :
    IsDensityGradientBoundedAbove U K ↔
      0 < K ∧
      ContDiff ℝ 2 U ∧
      (∫ x, Real.exp (-U x) = 1) ∧
      ∀ x v : E, iteratedFDeriv ℝ 2 U x ![v, v] ≤ K * ‖v‖ ^ 2 :=
  Iff.rfl

/-- Positivity of the upper Hessian bound `K` in `IsDensityGradientBoundedAbove U K`. -/
theorem IsDensityGradientBoundedAbove.pos {U : E → ℝ} {K : ℝ}
    (hU : IsDensityGradientBoundedAbove U K) : 0 < K :=
  hU.1

/-- `C^2` regularity of a potential satisfying `IsDensityGradientBoundedAbove`. -/
theorem IsDensityGradientBoundedAbove.contDiff {U : E → ℝ} {K : ℝ}
    (hU : IsDensityGradientBoundedAbove U K) : ContDiff ℝ 2 U :=
  hU.2.1

/-- Unit integral normalization `∫ exp(-U) = 1` from `IsDensityGradientBoundedAbove`. -/
theorem IsDensityGradientBoundedAbove.integral_exp_neg {U : E → ℝ} {K : ℝ}
    (hU : IsDensityGradientBoundedAbove U K) : ∫ x, Real.exp (-U x) = 1 :=
  hU.2.2.1

/-- Pointwise Hessian quadratic form upper bound from `IsDensityGradientBoundedAbove`. -/
theorem IsDensityGradientBoundedAbove.hessian_le {U : E → ℝ} {K : ℝ}
    (hU : IsDensityGradientBoundedAbove U K) (x v : E) :
    iteratedFDeriv ℝ 2 U x ![v, v] ≤ K * ‖v‖ ^ 2 :=
  hU.2.2.2 x v

/-- Monotonicity of `IsDensityGradientBoundedAbove` in the upper bound `K`. -/
theorem IsDensityGradientBoundedAbove.mono {U : E → ℝ} {K₁ K₂ : ℝ}
    (hU : IsDensityGradientBoundedAbove U K₁) (hK : K₁ ≤ K₂) :
    IsDensityGradientBoundedAbove U K₂ :=
  ⟨hU.pos.trans_le hK, hU.contDiff, hU.integral_exp_neg, fun x v ↦
    (hU.hessian_le x v).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩

/-- Integrability of `exp(-U)` from `IsDensityGradientBoundedAbove`. -/
theorem IsDensityGradientBoundedAbove.integrable_exp_neg {U : E → ℝ} {K : ℝ}
    (hU : IsDensityGradientBoundedAbove U K) : Integrable (fun x ↦ Real.exp (-U x)) :=
  integrable_of_integral_eq_one hU.integral_exp_neg

/-- `volume.withDensity (ofReal ∘ exp(-U))` is a probability measure when
`IsDensityGradientBoundedAbove U K`. -/
theorem IsDensityGradientBoundedAbove.isProbabilityMeasure_withDensity
    {U : E → ℝ} {K : ℝ} (hU : IsDensityGradientBoundedAbove U K) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))) :=
  isProbabilityMeasure_withDensity_of_integral_exp_neg hU.integral_exp_neg

/-- A normalized `C^2` potential `V : E → ℝ` with parameter `L > 0` whose density `exp(-V)`
integrates to `1` and whose Hessian quadratic form is bounded below by `(L⁻¹)^2`:
`(L⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V y ![v, v]`. -/
def IsPotentialUniformlyConvex (V : E → ℝ) (L : ℝ) : Prop :=
  0 < L ∧
  ContDiff ℝ 2 V ∧
  (∫ y, Real.exp (-V y) = 1) ∧
  ∀ y v : E, (L⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V y ![v, v]

/-- Characterization of `PaperLib.Geometry.Convex.IsPotentialUniformlyConvex`. -/
@[grind =]
theorem isPotentialUniformlyConvex_iff (V : E → ℝ) (L : ℝ) :
    IsPotentialUniformlyConvex V L ↔
      0 < L ∧
      ContDiff ℝ 2 V ∧
      (∫ y, Real.exp (-V y) = 1) ∧
      ∀ y v : E, (L⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V y ![v, v] :=
  Iff.rfl

/-- Positivity of the parameter `L` in `IsPotentialUniformlyConvex V L`. -/
theorem IsPotentialUniformlyConvex.pos {V : E → ℝ} {L : ℝ}
    (hV : IsPotentialUniformlyConvex V L) : 0 < L :=
  hV.1

/-- `C^2` regularity of a potential satisfying `IsPotentialUniformlyConvex`. -/
theorem IsPotentialUniformlyConvex.contDiff {V : E → ℝ} {L : ℝ}
    (hV : IsPotentialUniformlyConvex V L) : ContDiff ℝ 2 V :=
  hV.2.1

/-- Unit integral normalization `∫ exp(-V) = 1` from `IsPotentialUniformlyConvex`. -/
theorem IsPotentialUniformlyConvex.integral_exp_neg {V : E → ℝ} {L : ℝ}
    (hV : IsPotentialUniformlyConvex V L) : ∫ y, Real.exp (-V y) = 1 :=
  hV.2.2.1

/-- Pointwise Hessian quadratic form lower bound from `IsPotentialUniformlyConvex`. -/
theorem IsPotentialUniformlyConvex.le_hessian {V : E → ℝ} {L : ℝ}
    (hV : IsPotentialUniformlyConvex V L) (y v : E) :
    (L⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V y ![v, v] :=
  hV.2.2.2 y v

/-- Monotonicity of `IsPotentialUniformlyConvex` in the parameter `L` (larger `L` weakens `L⁻²`). -/
theorem IsPotentialUniformlyConvex.mono {V : E → ℝ} {L₁ L₂ : ℝ}
    (hV : IsPotentialUniformlyConvex V L₁) (hL : L₁ ≤ L₂) :
    IsPotentialUniformlyConvex V L₂ := by
  have hinv : L₂⁻¹ ≤ L₁⁻¹ := inv_anti₀ hV.pos hL
  have hinv0 : 0 ≤ L₂⁻¹ := inv_nonneg.2 (hV.pos.trans_le hL).le
  refine ⟨hV.pos.trans_le hL, hV.contDiff, hV.integral_exp_neg, fun y v ↦ ?_⟩
  refine le_trans ?_ (hV.le_hessian y v)
  gcongr

/-- Integrability of `exp(-V)` from `IsPotentialUniformlyConvex`. -/
theorem IsPotentialUniformlyConvex.integrable_exp_neg {V : E → ℝ} {L : ℝ}
    (hV : IsPotentialUniformlyConvex V L) : Integrable (fun y ↦ Real.exp (-V y)) :=
  integrable_of_integral_eq_one hV.integral_exp_neg

/-- `volume.withDensity (ofReal ∘ exp(-V))` is a probability measure when
`IsPotentialUniformlyConvex V L`. -/
theorem IsPotentialUniformlyConvex.isProbabilityMeasure_withDensity
    {V : E → ℝ} {L : ℝ} (hV : IsPotentialUniformlyConvex V L) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-V y))) :=
  isProbabilityMeasure_withDensity_of_integral_exp_neg hV.integral_exp_neg

/-- Shifting an unnormalized `C^2` potential `U` with `K > 0` and `D^2 U ⪯ K I` by
`log ∫ exp(-U)` produces a normalized potential satisfying `IsDensityGradientBoundedAbove`. -/
theorem isDensityGradientBoundedAbove_add_log_integral {U : E → ℝ} {K : ℝ}
    (hK : 0 < K) (hU : ContDiff ℝ 2 U) (hZ : 0 < ∫ x, Real.exp (-U x))
    (hHess : ∀ x v : E, iteratedFDeriv ℝ 2 U x ![v, v] ≤ K * ‖v‖ ^ 2) :
    IsDensityGradientBoundedAbove (fun x ↦ U x + Real.log (∫ y, Real.exp (-U y))) K := by
  refine ⟨hK, hU.add contDiff_const, integral_exp_neg_add_log_integral hZ, fun x v ↦ ?_⟩
  rw [congrFun (TauCeti.iteratedFDeriv_succ_add_const U _ 1) x]
  exact hHess x v

/-- Shifting an unnormalized `C^2` potential `V` with `L > 0` and `D^2 V ⪰ L⁻² I` by
`log ∫ exp(-V)` produces a normalized potential satisfying `IsPotentialUniformlyConvex`. -/
theorem isPotentialUniformlyConvex_add_log_integral {V : E → ℝ} {L : ℝ}
    (hL : 0 < L) (hV : ContDiff ℝ 2 V) (hZ : 0 < ∫ y, Real.exp (-V y))
    (hHess : ∀ y v : E, (L⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V y ![v, v]) :
    IsPotentialUniformlyConvex (fun y ↦ V y + Real.log (∫ z, Real.exp (-V z))) L := by
  refine ⟨hL, hV.add contDiff_const, integral_exp_neg_add_log_integral hZ, fun y v ↦ ?_⟩
  rw [congrFun (TauCeti.iteratedFDeriv_succ_add_const V _ 1) y]
  exact hHess y v

end Potentials

/-! ### Universe-Polymorphic Quadratic, Lipschitz, and Pushforward Helpers -/

section Helpers

universe u v

/-- Composition with a continuous affine map `y ↦ c + A y` scales Lipschitz constants by
`‖A‖₊`. -/
theorem lipschitzWith_clm_comp {E : Type u} {F : Type v} {G : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C : ℝ≥0} {f : E → F} (hf : LipschitzWith C f) (A : F →L[ℝ] G) (c : G) :
    LipschitzWith (‖A‖₊ * C) (fun x ↦ c + A (f x)) := by
  simpa only [one_mul, Function.comp_def] using
    (isometry_add_left c).lipschitzWith.comp (A.lipschitzWith.comp hf)

/-- If `f : E → ℝ` is `C^2` on a complete real inner product space `E` and
`‖fderiv ℝ (gradient f) x‖ ≤ C` everywhere, then `gradient f` is `C`-Lipschitz. -/
theorem lipschitzWith_gradient_of_norm_fderiv_le {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : E, ‖fderiv ℝ (gradient f) x‖ ≤ C) :
    LipschitzWith ⟨C, hC⟩ (gradient f) :=
  lipschitzWith_of_nnNorm_fderiv_le
    ((hf.gradient_right (by norm_num)).differentiable one_ne_zero)
    fun x ↦ NNReal.coe_le_coe.mp (hbound x)

/-- Exact Hessian quadratic form of `x ↦ (a / 2) * ‖x‖ ^ 2 + c` on any real inner product
space. -/
theorem iteratedFDeriv_two_half_mul_norm_sq_add {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a c : ℝ) (x v : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + c) x ![v, v] = a * ‖v‖ ^ 2 := by
  have h1 : ∀ y : E, HasFDerivAt (fun z : E ↦ a / 2 * ‖z‖ ^ 2 + c) (a • innerSL ℝ y) y := by
    intro y
    have hadd := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (a / 2)).add_const c
    convert hadd using 1
    ext w
    change a * ((innerSL ℝ) y) w = (a / 2) • ((2 : ℕ) • ((innerSL ℝ) y) w)
    rw [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hf1 : fderiv ℝ (fun z : E ↦ a / 2 * ‖z‖ ^ 2 + c) = ⇑(a • innerSL ℝ) := by
    ext y w
    rw [(h1 y).fderiv]
    rfl
  rw [iteratedFDeriv_two_apply, hf1, (a • innerSL ℝ).fderiv]
  change a * ((innerSL ℝ) v) v = a * ‖v‖ ^ 2
  rw [innerSL_apply_apply ℝ v v, real_inner_self_eq_norm_sq]

/-- Pushforward of `volume.withDensity (ofReal ∘ p)` under nonzero scalar dilation `x ↦ α • x`. -/
theorem map_smul_withDensity_ofReal {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
    {α : ℝ} (hα : α ≠ 0) (p : E → ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map (fun x ↦ α • x) =
      volume.withDensity fun y ↦
        ENNReal.ofReal (|(α ^ Module.finrank ℝ E)⁻¹| * p (α⁻¹ • y)) := by
  let u : ℝˣ := Units.mk0 α hα
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft u
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = α ^ Module.finrank ℝ E := by
    have hlin : (A : E →ₗ[ℝ] E) = α • LinearMap.id := LinearMap.ext fun x ↦ rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hmap := Measure.map_affine_withDensity (volume : Measure E) A 0
    (fun x ↦ ENNReal.ofReal (p x))
  have hfun : (fun x : E ↦ (0 : E) + A x) = fun x ↦ α • x := funext fun x ↦ zero_add (A x)
  rw [hfun] at hmap
  rw [hmap]
  congr 1
  ext y
  have hsymm : A.symm (y - 0) = α⁻¹ • y := by
    rw [sub_zero]
    rfl
  rw [hsymm, hdet, ENNReal.ofReal_mul (abs_nonneg _)]

end Helpers

/-! ### Unconditional Gaussian Scaling Contraction -/

section GaussianContraction

private lemma integral_exp_neg_mul_norm_sq (d : ℕ) (a : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-a * ‖x‖ ^ 2) =
      (Real.sqrt (Real.pi / a)) ^ d := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖x‖ ^ 2)) =
      fun x ↦ (fun y : Fin d → ℝ ↦ ∏ k : Fin d, Real.exp (-a * (y k) ^ 2)) (e x) := by
    ext x
    rw [EuclideanSpace.norm_sq_eq x, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [e, Real.norm_eq_abs, sq_abs]
  rw [hcomp]
  dsimp only [e]
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ ↦ ∏ k : Fin d, Real.exp (-a * (y k) ^ 2))]
  have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  rw [hpi, integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (u : ℝ) ↦ Real.exp (-a * u ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact integral_gaussian a

private lemma integral_exp_neg_half_mul_norm_sq_add (d : ℕ) (a c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(a / 2 * ‖x‖ ^ 2 + c)) =
      Real.exp (-c) * (Real.sqrt (2 * Real.pi / a)) ^ d := by
  have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(a / 2 * ‖x‖ ^ 2 + c))) =
      fun x ↦ Real.exp (-c) * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
    ext x
    rw [neg_add, Real.exp_add, mul_comm]
    ring_nf
  rw [hsplit, integral_const_mul, integral_exp_neg_mul_norm_sq d (a / 2),
    show Real.pi / (a / 2) = 2 * Real.pi / a by ring]

private lemma contDiff_half_mul_norm_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a c : ℝ) :
    ContDiff ℝ 2 (fun x : E ↦ a / 2 * ‖x‖ ^ 2 + c) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const

private lemma sqrt_two_mul_pi_div_inv_sq {L : ℝ} (hL : 0 < L) :
    Real.sqrt (2 * Real.pi / (L⁻¹) ^ 2) = Real.sqrt (2 * Real.pi) * L := by
  have harg : 2 * Real.pi / (L⁻¹) ^ 2 = 2 * Real.pi * L ^ 2 := by
    field_simp [hL.ne']
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]

private lemma eq_nat_mul_log_of_exp_neg_mul_pow_eq_one {d : ℕ} {c r : ℝ} (hr : 0 < r)
    (h : Real.exp (-c) * r ^ d = 1) : c = (d : ℝ) * Real.log r := by
  have h1 : Real.exp (-c) = (r ^ d)⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : Real.exp (-c) = Real.exp (-((d : ℝ) * Real.log r)) := by
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr]
  linarith [Real.exp_injective h2]

/-- The normalized quadratic Gaussian potential
`U(x) = (K / 2) * ‖x‖ ^ 2 + d * log (√(2π / K))` satisfies
`IsDensityGradientBoundedAbove U K`. -/
theorem isDensityGradientBoundedAbove_gaussianQuad (d : ℕ) {K : ℝ} (hK : 0 < K) :
    IsDensityGradientBoundedAbove
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        K / 2 * ‖x‖ ^ 2 + (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi / K))) K := by
  refine ⟨hK, contDiff_half_mul_norm_sq_add K _, ?_, fun x v ↦ ?_⟩
  · have hpos : 0 < Real.sqrt (2 * Real.pi / K) := by positivity
    rw [integral_exp_neg_half_mul_norm_sq_add, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hpos, inv_mul_cancel₀ (pow_ne_zero d hpos.ne')]
  · rw [iteratedFDeriv_two_half_mul_norm_sq_add]

/-- The normalized quadratic Gaussian potential
`V(y) = (L⁻¹ ^ 2 / 2) * ‖y‖ ^ 2 + d * log (√(2π) * L)` satisfies
`IsPotentialUniformlyConvex V L`. -/
theorem isPotentialUniformlyConvex_gaussianQuad (d : ℕ) {L : ℝ} (hL : 0 < L) :
    IsPotentialUniformlyConvex
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 + (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * L)) L := by
  refine ⟨hL, contDiff_half_mul_norm_sq_add ((L⁻¹) ^ 2) _, ?_, fun y v ↦ ?_⟩
  · have hpos : 0 < Real.sqrt (2 * Real.pi) * L := by positivity
    rw [integral_exp_neg_half_mul_norm_sq_add, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hpos, sqrt_two_mul_pi_div_inv_sq hL, inv_mul_cancel₀ (pow_ne_zero d hpos.ne')]
  · rw [iteratedFDeriv_two_half_mul_norm_sq_add]

/-- Unconditional verification of Kolesnikov's contraction principle on scaled quadratic Gaussian
potentials `U(x) = (K / 2) * ‖x‖ ^ 2 + c_U` and `V(y) = (L⁻¹ ^ 2 / 2) * ‖y‖ ^ 2 + c_V` realized by
`φ(x) = (L * √K / 2) * ‖x‖ ^ 2`, with `gradient φ x = (L * √K) • x`. -/
theorem gaussian_kolesnikov_contraction (d : ℕ) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      K / 2 * ‖x‖ ^ 2 + (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi / K))
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 + (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * L)
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (L * Real.sqrt K / 2) * ‖x‖ ^ 2
    IsDensityGradientBoundedAbove U K ∧
    IsPotentialUniformlyConvex V L ∧
    ConvexOn ℝ Set.univ φ ∧
    Differentiable ℝ φ ∧
    (∀ x, gradient φ x = (L * Real.sqrt K) • x) ∧
    (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))).map (gradient φ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y))) ∧
    LipschitzWith ⟨L * Real.sqrt K, by positivity⟩ (gradient φ) := by
  intro U V φ
  have hα_pos : 0 < L * Real.sqrt K := by positivity
  -- Step 1: regularity, convexity, explicit gradient, and Lipschitz constant for `φ`
  have hgrad : ∀ x, gradient φ x = (L * Real.sqrt K) • x := fun x ↦ by
    simpa [φ] using TauCeti.gradient_mul_norm_sq_add (L * Real.sqrt K) 0 x
  have hgrad_fn : gradient φ = fun x ↦ (L * Real.sqrt K) • x := funext hgrad
  have hdiff : Differentiable ℝ φ := by
    simpa [φ] using (contDiff_half_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d))
      (L * Real.sqrt K) 0).differentiable (by norm_num)
  have hconv : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using TauCeti.convexOn_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d))
      convex_univ hα_pos.le 0
  have hlip : LipschitzWith ⟨L * Real.sqrt K, hα_pos.le⟩ (gradient φ) := by
    rw [hgrad_fn]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hle := (_root_.lipschitzWith_smul (β := EuclideanSpace ℝ (Fin d))
      (L * Real.sqrt K)).dist_le_mul x y
    rw [coe_nnNorm, Real.norm_of_nonneg hα_pos.le] at hle
    exact hle
  refine ⟨isDensityGradientBoundedAbove_gaussianQuad d hK,
    isPotentialUniformlyConvex_gaussianQuad d hL, hconv, hdiff, hgrad, ?_, hlip⟩
  -- Step 2: Haar change-of-variables for the pushforward density under `x ↦ (L * √K) • x`
  rw [hgrad_fn, map_smul_withDensity_ofReal hα_pos.ne']
  congr 1
  ext y
  rw [finrank_euclideanSpace_fin]
  have hnorm : ‖(L * Real.sqrt K)⁻¹ • y‖ ^ 2 = (L * Real.sqrt K)⁻¹ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), mul_pow]
  have hquad : K / 2 * ((L * Real.sqrt K)⁻¹ ^ 2 * ‖y‖ ^ 2) = (L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 := by
    have hsq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
    calc K / 2 * ((L * Real.sqrt K)⁻¹ ^ 2 * ‖y‖ ^ 2)
        = (K / (Real.sqrt K) ^ 2) * ((L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2) := by ring
      _ = (K / K) * ((L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2) := by rw [hsq]
      _ = (L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 := by rw [div_self hK.ne', one_mul]
  have hjac : |((L * Real.sqrt K) ^ d)⁻¹| *
      Real.exp (-((d : ℝ) * Real.log (Real.sqrt (2 * Real.pi / K)))) =
      Real.exp (-((d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * L))) := by
    have h1 : 0 < Real.sqrt (2 * Real.pi / K) := by positivity
    have h2 : 0 < Real.sqrt (2 * Real.pi) * L := by positivity
    rw [abs_of_pos (inv_pos.mpr (pow_pos hα_pos d)), Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h2,
      ← mul_inv, ← mul_pow]
    congr 1
    have hrt : Real.sqrt (2 * Real.pi / K) * (L * Real.sqrt K) =
        Real.sqrt (2 * Real.pi) * L := by
      rw [Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hK).ne']
    rw [mul_comm, hrt]
  have hexp : |((L * Real.sqrt K) ^ d)⁻¹| * Real.exp (-U ((L * Real.sqrt K)⁻¹ • y)) =
      Real.exp (-V y) := by
    dsimp only [U, V]
    rw [hnorm, neg_add, Real.exp_add, Real.exp_neg (K / 2 * _), hquad, ← Real.exp_neg,
      mul_left_comm, hjac, ← Real.exp_add, ← neg_add, add_comm]
  rw [hexp]

/-- Unconditional Gaussian contraction verification for any normalizing additive constants
`c₁, c₂ : ℝ` satisfying `∫ exp(-((K / 2) * ‖x‖ ^ 2 + c₁)) = 1` and
`∫ exp(-((L⁻¹ ^ 2 / 2) * ‖y‖ ^ 2 + c₂)) = 1`. -/
theorem gaussian_kolesnikov_contraction_of_normalized (d : ℕ) {K L c₁ c₂ : ℝ} (hK : 0 < K)
    (hL : 0 < L)
    (hIntU : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(K / 2 * ‖x‖ ^ 2 + c₁)) = 1)
    (hIntV : ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-((L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 + c₂)) = 1) :
    let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ K / 2 * ‖x‖ ^ 2 + c₁
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (L⁻¹) ^ 2 / 2 * ‖y‖ ^ 2 + c₂
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (L * Real.sqrt K / 2) * ‖x‖ ^ 2
    IsDensityGradientBoundedAbove U K ∧
    IsPotentialUniformlyConvex V L ∧
    ConvexOn ℝ Set.univ φ ∧
    Differentiable ℝ φ ∧
    (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))).map (gradient φ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y))) ∧
    LipschitzWith ⟨L * Real.sqrt K, by positivity⟩ (gradient φ) := by
  intro U V φ
  have hU_exp : Real.exp (-c₁) * (Real.sqrt (2 * Real.pi / K)) ^ d = 1 :=
    (integral_exp_neg_half_mul_norm_sq_add d K c₁).symm.trans hIntU
  have hV_exp : Real.exp (-c₂) * (Real.sqrt (2 * Real.pi) * L) ^ d = 1 := by
    have h := (integral_exp_neg_half_mul_norm_sq_add d ((L⁻¹) ^ 2) c₂).symm.trans hIntV
    rwa [sqrt_two_mul_pi_div_inv_sq hL] at h
  have hc₁ : c₁ = (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi / K)) :=
    eq_nat_mul_log_of_exp_neg_mul_pow_eq_one (by positivity) hU_exp
  have hc₂ : c₂ = (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * L) :=
    eq_nat_mul_log_of_exp_neg_mul_pow_eq_one (by positivity) hV_exp
  subst hc₁ hc₂
  obtain ⟨hU, hV, hconv, hdiff, _, hmap, hlip⟩ := gaussian_kolesnikov_contraction d hK hL
  exact ⟨hU, hV, hconv, hdiff, hmap, hlip⟩

example :
    ∃ (U V : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDensityGradientBoundedAbove U 4 ∧
      IsPotentialUniformlyConvex V 3 ∧
      ConvexOn ℝ Set.univ φ ∧
      Differentiable ℝ φ ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))).map (gradient φ) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y))) ∧
      LipschitzWith ⟨6, by norm_num⟩ (gradient φ) := by
  obtain ⟨hU, hV, hconv, hdiff, _, hmap, hlip⟩ :=
    gaussian_kolesnikov_contraction 2 (K := 4) (L := 3) (by norm_num) (by norm_num)
  have h6 : (⟨6, by norm_num⟩ : ℝ≥0) = ⟨3 * Real.sqrt 4, by positivity⟩ := by
    ext
    have hsqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp
    rw [hsqrt]
    norm_num
  exact ⟨_, _, _, hU, hV, hconv, hdiff, hmap, h6 ▸ hlip⟩

end GaussianContraction

end PaperLib.Geometry.Convex
