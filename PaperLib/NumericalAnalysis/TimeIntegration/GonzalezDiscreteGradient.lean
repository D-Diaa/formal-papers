/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gonzalez Discrete Gradients and Partitioned Discrete Derivatives

Hilbert-space infrastructure for Gonzalez discrete gradients and partitioned discrete derivatives:

1. **Hilbert-space gradient identities (`PaperLib.NumericalAnalysis.gradient_inner_right`,
   `PaperLib.NumericalAnalysis.gradient_quadratic`)**: extensions of Mathlib's `gradient` for
   right-slot inner products and self-adjoint quadratic forms `u ↦ (1 / 2) * ⟪u, A u⟫_ℝ`.
2. **Gonzalez midpoint-corrected discrete gradient
   (`PaperLib.NumericalAnalysis.gonzalezDiscreteGrad`)**: rank-one directionality correction along
   `y - x` relative to `thetaWeight 0 x y`, unconditional directionality
   `⟪gonzalezDiscreteGrad f x y, y - x⟫_ℝ = f y - f x`, exactness on linear and quadratic forms,
   and Lipschitz-gradient midpoint consistency `(K / 4) * ‖y - x‖`.
3. **Partitioned Gonzalez discrete gradients
   (`PaperLib.NumericalAnalysis.partitionedGonzalezGrad₁`,
   `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₂`)**: endpoint-averaged discrete
   derivatives on product Hilbert spaces `E₁ × E₂`, partitioned directionality, separable
   kinetic-minus-potential splitting, and exact velocity formulas for configuration-dependent
   and constant self-adjoint mass operators.

## Main definitions

- `PaperLib.NumericalAnalysis.gonzalezDiscreteGrad`: Gonzalez midpoint-corrected discrete gradient
  of `f : E → ℝ` between `x` and `y`.
- `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₁`,
  `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₂`: partitioned Gonzalez discrete gradients of
  `F : E₁ → E₂ → ℝ` across `(q₀, v₀) → (q₁, v₁)`.

## Main results

- `PaperLib.NumericalAnalysis.gradient_inner_right`,
  `PaperLib.NumericalAnalysis.gradient_quadratic`: right inner-product and self-adjoint
  quadratic-form gradient formulas.
- `PaperLib.NumericalAnalysis.gonzalezDiscreteGrad_self`,
  `PaperLib.NumericalAnalysis.inner_gonzalezDiscreteGrad_sub`,
  `PaperLib.NumericalAnalysis.smul_inner_gonzalezDiscreteGrad_of_sub_eq`,
  `PaperLib.NumericalAnalysis.gonzalezDiscreteGrad_quadratic`,
  `PaperLib.NumericalAnalysis.norm_gonzalezDiscreteGrad_sub_gradient_le`: diagonal consistency,
  unconditional directionality, quadratic exactness, and sharp Lipschitz midpoint consistency.
- `PaperLib.NumericalAnalysis.inner_partitionedGonzalezGrad_add`,
  `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₁_sub_potential`,
  `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₂_sub_potential`,
  `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₂_kinetic`,
  `PaperLib.NumericalAnalysis.partitionedGonzalezGrad₂_constKinetic`: partitioned directionality,
  kinetic-minus-potential splitting, and kinetic-energy discrete gradient formulas.

## References

- O. Gonzalez, *Time integration and discrete Hamiltonian systems*, J. Nonlinear Sci. **6**
  (1996), no. 5, 449–467, doi:10.1007/BF02440162.
- R. I. McLachlan, G. R. W. Quispel, and N. Robidoux, *Geometric integration using discrete
  gradients*, Philos. Trans. R. Soc. Lond. Ser. A Math. Phys. Eng. Sci. **357** (1999), no. 1754,
  1021–1045, doi:10.1098/rsta.1999.0363.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**,
  Springer-Verlag, Berlin, 2002, Ch. IV, ISBN 978-3-540-43003-2, doi:10.1007/978-3-662-05018-7.
- B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge Monographs on Applied
  and Computational Mathematics **14**, Cambridge University Press, Cambridge, 2005,
  ISBN 978-0-521-77290-7, doi:10.1017/CBO9780511614118.

## Tags

Gonzalez discrete gradient, Riesz gradient, partitioned discrete derivative, directionality,
geometric numerical integration
-/

public section

open scoped InnerProductSpace
open NumericalAnalysis (thetaWeight thetaWeight_zero)

namespace PaperLib.NumericalAnalysis

section GradientIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `u ↦ ⟪u, a⟫_ℝ` is `a`. -/
@[simp]
lemma gradient_inner_right (a x : E) : gradient (fun u ↦ ⟪u, a⟫_ℝ) x = a := by
  have h : (fun u ↦ ⟪u, a⟫_ℝ) = fun u ↦ ⟪a, u⟫_ℝ := funext fun u ↦ real_inner_comm a u
  rw [h, TauCeti.gradient_inner_const_left]

/-- The gradient of the quadratic form `u ↦ (1 / 2) * ⟪u, A u⟫` for a self-adjoint
continuous linear operator `A` is `A x`. -/
theorem gradient_quadratic (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x : E) :
    gradient (fun u ↦ (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ) x = A x := by
  have h1 : HasFDerivAt (fun u ↦ ⟪u, A u⟫_ℝ)
      ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ E).prod A)) x :=
    (hasFDerivAt_id x).inner ℝ (A.hasFDerivAt (x := x))
  have h2 := h1.const_mul (1 / 2 : ℝ)
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hadj : ⟪x, A v⟫_ℝ = ⟪A x, v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq]
  rw [hadj, real_inner_comm v (A x)]
  ring

end GradientIdentities

section GonzalezDiscreteGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Gonzalez discrete gradient of `f : E → ℝ` between states `x` and `y`, defined by adding
the rank-one directionality correction along `y - x` to the midpoint gradient at
`thetaWeight 0 x y`. -/
@[expose] noncomputable def gonzalezDiscreteGrad (f : E → ℝ) (x y : E) : E :=
  let z := thetaWeight (0 : ℝ) x y
  let v := y - x
  let g := gradient f z
  g + ((f y - f x - ⟪g, v⟫_ℝ) / ‖v‖ ^ 2) • v

/-- Definitional unfolding of `gonzalezDiscreteGrad`. -/
lemma gonzalezDiscreteGrad_def (f : E → ℝ) (x y : E) :
    gonzalezDiscreteGrad f x y =
      gradient f (thetaWeight (0 : ℝ) x y) +
        ((f y - f x - ⟪gradient f (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ) / ‖y - x‖ ^ 2) •
          (y - x) :=
  rfl

/-- Diagonal evaluation `gonzalezDiscreteGrad f x x = gradient f x`. -/
@[simp, grind =]
lemma gonzalezDiscreteGrad_self (f : E → ℝ) (x : E) :
    gonzalezDiscreteGrad f x x = gradient f x := by
  simp [gonzalezDiscreteGrad_def]

/-- **Directionality property of the Gonzalez discrete gradient**: the inner product of
`gonzalezDiscreteGrad f x y` with `y - x` equals `f y - f x` for all `x, y : E`. -/
@[simp, grind =]
theorem inner_gonzalezDiscreteGrad_sub (f : E → ℝ) (x y : E) :
    ⟪gonzalezDiscreteGrad f x y, y - x⟫_ℝ = f y - f x := by
  rw [gonzalezDiscreteGrad_def]
  set v := y - x
  by_cases hv : v = 0
  · have hxy : y = x := sub_eq_zero.mp hv
    simp [hv, hxy]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ hv2]
    ring

/-- Time-step increment form of directionality: when `y - x = h • vMid`, scaling the inner product
by `h` recovers `f y - f x`. -/
theorem smul_inner_gonzalezDiscreteGrad_of_sub_eq {f : E → ℝ} {x y vMid : E} {h : ℝ}
    (hstep : y - x = h • vMid) :
    h * ⟪gonzalezDiscreteGrad f x y, vMid⟫_ℝ = f y - f x := by
  rw [← real_inner_smul_right, ← hstep, inner_gonzalezDiscreteGrad_sub]

/-- The Gonzalez discrete gradient of a constant function is zero. -/
@[simp]
lemma gonzalezDiscreteGrad_const (c : ℝ) (x y : E) :
    gonzalezDiscreteGrad (fun _ ↦ c) x y = 0 := by
  simp [gonzalezDiscreteGrad_def, gradient_fun_const]

/-- Adding a constant to `f` leaves `gonzalezDiscreteGrad` invariant. -/
lemma gonzalezDiscreteGrad_add_const (f : E → ℝ) (c : ℝ) (x y : E) :
    gonzalezDiscreteGrad (fun u ↦ f u + c) x y = gonzalezDiscreteGrad f x y := by
  simp [gonzalezDiscreteGrad_def, TauCeti.gradient_add_const]

/-- Subtracting a constant from `f` leaves `gonzalezDiscreteGrad` invariant. -/
lemma gonzalezDiscreteGrad_sub_const (f : E → ℝ) (c : ℝ) (x y : E) :
    gonzalezDiscreteGrad (fun u ↦ f u - c) x y = gonzalezDiscreteGrad f x y := by
  simpa [sub_eq_add_neg] using gonzalezDiscreteGrad_add_const f (-c) x y

/-- Negation equivariance of `gonzalezDiscreteGrad`. -/
lemma gonzalezDiscreteGrad_neg (f : E → ℝ) (x y : E) :
    gonzalezDiscreteGrad (fun u ↦ -f u) x y = -gonzalezDiscreteGrad f x y := by
  rw [gonzalezDiscreteGrad_def, gonzalezDiscreteGrad_def]
  have hg : gradient (fun u ↦ -f u) (thetaWeight (0 : ℝ) x y) =
      -gradient f (thetaWeight (0 : ℝ) x y) := by
    change gradient (-f) (thetaWeight (0 : ℝ) x y) = _
    rw [TauCeti.gradient_neg]
  rw [hg]
  have hnum :
      (-f y - -f x - ⟪-gradient f (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ) =
        -(f y - f x - ⟪gradient f (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ) := by
    rw [inner_neg_left]
    ring
  rw [hnum, neg_div, neg_smul, neg_add]

/-- Scalar homogeneity of `gonzalezDiscreteGrad`. -/
lemma gonzalezDiscreteGrad_const_mul (c : ℝ) (f : E → ℝ) (x y : E) :
    gonzalezDiscreteGrad (fun u ↦ c * f u) x y = c • gonzalezDiscreteGrad f x y := by
  rw [gonzalezDiscreteGrad_def, gonzalezDiscreteGrad_def]
  have hg : gradient (fun u ↦ c * f u) (thetaWeight (0 : ℝ) x y) =
      c • gradient f (thetaWeight (0 : ℝ) x y) := by
    change gradient (c • f) (thetaWeight (0 : ℝ) x y) = _
    rw [TauCeti.gradient_const_smul c, RCLike.conj_to_real]
  rw [hg]
  simp only [inner_smul_left, conj_trivial, smul_add, smul_smul]
  congr 2
  ring

/-- Additivity of `gonzalezDiscreteGrad` when both summands are differentiable at the midpoint. -/
lemma gonzalezDiscreteGrad_add {f g : E → ℝ} {x y : E}
    (hf : DifferentiableAt ℝ f (thetaWeight (0 : ℝ) x y))
    (hg : DifferentiableAt ℝ g (thetaWeight (0 : ℝ) x y)) :
    gonzalezDiscreteGrad (fun u ↦ f u + g u) x y =
      gonzalezDiscreteGrad f x y + gonzalezDiscreteGrad g x y := by
  rw [gonzalezDiscreteGrad_def, gonzalezDiscreteGrad_def, gonzalezDiscreteGrad_def]
  have hsum : gradient (fun u ↦ f u + g u) (thetaWeight (0 : ℝ) x y) =
      gradient f (thetaWeight (0 : ℝ) x y) + gradient g (thetaWeight (0 : ℝ) x y) := by
    change gradient (f + g) (thetaWeight (0 : ℝ) x y) = _
    rw [TauCeti.gradient_add hf hg]
  rw [hsum]
  simp only [inner_add_left]
  have hnum :
      (f y + g y - (f x + g x) -
        (⟪gradient f (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ +
          ⟪gradient g (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ)) / ‖y - x‖ ^ 2 =
      (f y - f x - ⟪gradient f (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ) / ‖y - x‖ ^ 2 +
        (g y - g x - ⟪gradient g (thetaWeight (0 : ℝ) x y), y - x⟫_ℝ) / ‖y - x‖ ^ 2 := by
    ring
  rw [hnum, add_smul]
  abel

/-- Subtractivity of `gonzalezDiscreteGrad` when both terms are differentiable at the midpoint. -/
lemma gonzalezDiscreteGrad_sub {f g : E → ℝ} {x y : E}
    (hf : DifferentiableAt ℝ f (thetaWeight (0 : ℝ) x y))
    (hg : DifferentiableAt ℝ g (thetaWeight (0 : ℝ) x y)) :
    gonzalezDiscreteGrad (fun u ↦ f u - g u) x y =
      gonzalezDiscreteGrad f x y - gonzalezDiscreteGrad g x y := by
  have h : (fun u ↦ f u - g u) = fun u ↦ f u + (-g) u := funext fun u ↦ sub_eq_add_neg _ _
  have hneg : gonzalezDiscreteGrad (-g) x y = -gonzalezDiscreteGrad g x y :=
    gonzalezDiscreteGrad_neg g x y
  rw [h, gonzalezDiscreteGrad_add hf hg.neg, hneg, sub_eq_add_neg]

/-- Exactness of `gonzalezDiscreteGrad` on `u ↦ ⟪a, u⟫_ℝ`. -/
@[simp]
lemma gonzalezDiscreteGrad_inner_left (a x y : E) :
    gonzalezDiscreteGrad (fun u ↦ ⟪a, u⟫_ℝ) x y = a := by
  rw [gonzalezDiscreteGrad_def, TauCeti.gradient_inner_const_left]
  have hsub : ⟪a, y⟫_ℝ - ⟪a, x⟫_ℝ - ⟪a, y - x⟫_ℝ = 0 := by
    rw [inner_sub_right]
    ring
  simp [hsub]

/-- Exactness of `gonzalezDiscreteGrad` on `u ↦ ⟪u, a⟫_ℝ`. -/
@[simp]
lemma gonzalezDiscreteGrad_inner_right (a x y : E) :
    gonzalezDiscreteGrad (fun u ↦ ⟪u, a⟫_ℝ) x y = a := by
  have h : (fun u ↦ ⟪u, a⟫_ℝ) = fun u ↦ ⟪a, u⟫_ℝ := funext fun u ↦ real_inner_comm a u
  rw [h, gonzalezDiscreteGrad_inner_left]

/-- **Exactness on quadratic forms**: for any self-adjoint operator `A : E →L[ℝ] E`, the Gonzalez
discrete gradient of `u ↦ (1 / 2) * ⟪u, A u⟫` between `x` and `y` equals the midpoint value
`A (thetaWeight 0 x y)` without any correction term. -/
theorem gonzalezDiscreteGrad_quadratic (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x y : E) :
    gonzalezDiscreteGrad (fun u ↦ (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ) x y =
      A (thetaWeight (0 : ℝ) x y) := by
  rw [gonzalezDiscreteGrad_def, gradient_quadratic A hA]
  set z := thetaWeight (0 : ℝ) x y
  have hquad :
      (1 / 2 : ℝ) * ⟪y, A y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪A z, y - x⟫_ℝ = 0 := by
    have hz : A z = (1 / 2 : ℝ) • (A x + A y) := by
      dsimp only [z]
      rw [thetaWeight_zero, map_smul, map_add]
    have hadj : ⟪y, A x⟫_ℝ = ⟪A y, x⟫_ℝ := by
      simpa [hA.adjoint_eq] using ContinuousLinearMap.adjoint_inner_right A y x
    rw [hz, inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      ← hadj, ← real_inner_comm y (A x), real_inner_comm x (A x), real_inner_comm y (A y)]
    simp only [conj_trivial]
    ring
  rw [hquad]
  simp

omit [CompleteSpace E] in
private lemma line_mem_segment {x y : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ segment ℝ x y := by
  refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  module

omit [CompleteSpace E] in
private lemma line_sub_midpoint {x y : E} (t : ℝ) :
    (x + t • (y - x)) - thetaWeight (0 : ℝ) x y = (t - 1 / 2 : ℝ) • (y - x) := by
  rw [thetaWeight_zero]
  module

private lemma intervalIntegral_abs_sub_half :
    ∫ t in (0 : ℝ)..1, |t - 1 / 2| = (1 / 4 : ℝ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 2|) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have hleft :
      ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) := by
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  have hright :
      ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht.1.le)
  have hl : ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) = (1 / 8 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ s / 2 - s ^ 2 / 2) (1 / 2 - t) t := by
      intro t _
      refine (((hasDerivAt_id t).div_const 2).sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 (1 / 2))]
    norm_num
  have hr : ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) = (1 / 8 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s / 2) (t - 1 / 2) t := by
      intro t _
      refine (((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_id t).div_const 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable (1 / 2) 1)]
    norm_num
  rw [hleft, hright, hl, hr]
  norm_num

private lemma directional_residual_eq_integral {f : E → ℝ} {x y g : E}
    (hf : ∀ u ∈ segment ℝ x y, DifferentiableAt ℝ f u)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradient f (x + t • (y - x)) - g, y - x⟫_ℝ) MeasureTheory.volume 0 1) :
    f y - f x - ⟪g, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • (y - x)) - g, y - x⟫_ℝ := by
  let v := y - x
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪g, v⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ ⟪gradient f (x + t • v) - g, v⟫_ℝ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t :=
      (hf (x + t • v) (line_mem_segment ht)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g, v⟫_ℝ) (1 * ⟪g, v⟫_ℝ) t :=
      (hasDerivAt_id t).mul_const ⟪g, v⟫_ℝ
    refine (hcomp.sub hlin).congr_deriv ?_
    rw [← inner_gradient_left, inner_sub_left, one_mul]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint
  have hφ0 : φ 0 = f x := by simp [φ]
  have hφ1 : φ 1 = f y - ⟪g, v⟫_ℝ := by
    have hxy : x + (1 : ℝ) • v = y := by simp [v]
    dsimp only [φ]
    rw [hxy, one_mul]
  rw [hφ1, hφ0] at hsub
  linarith

private lemma continuousOn_inner_gradient_sub {f : E → ℝ} {x y g : E} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ u ∈ segment ℝ x y, ∀ w ∈ segment ℝ x y,
      ‖gradient f u - gradient f w‖ ≤ K * ‖u - w‖) :
    ContinuousOn (fun t : ℝ ↦ ⟪gradient f (x + t • (y - x)) - g, y - x⟫_ℝ)
      (Set.Icc (0 : ℝ) 1) := by
  set v := y - x
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / (K * ‖v‖ ^ 2 + 1), div_pos hε (by positivity), fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsub :
      ⟪gradient f (x + s • v) - g, v⟫_ℝ - ⟪gradient f (x + t • v) - g, v⟫_ℝ =
        ⟪gradient f (x + s • v) - gradient f (x + t • v), v⟫_ℝ := by
    simp only [inner_sub_left]
    ring
  rw [hsub]
  calc
    |⟪gradient f (x + s • v) - gradient f (x + t • v), v⟫_ℝ|
        ≤ ‖gradient f (x + s • v) - gradient f (x + t • v)‖ * ‖v‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (K * ‖(x + s • v) - (x + t • v)‖) * ‖v‖ := by
      gcongr
      exact hLip _ (line_mem_segment hs) _ (line_mem_segment ht)
    _ = (K * ‖v‖ ^ 2) * |s - t| := by
      have hvec : (x + s • v) - (x + t • v) = (s - t) • v := by
        rw [sub_smul]
        abel
      rw [hvec, norm_smul, Real.norm_eq_abs]
      ring
    _ ≤ (K * ‖v‖ ^ 2 + 1) * |s - t| := by
      gcongr
      linarith
    _ < (K * ‖v‖ ^ 2 + 1) * (ε / (K * ‖v‖ ^ 2 + 1)) := by
      gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **First-order consistency / midpoint discrepancy estimate**: if `f : E → ℝ` is differentiable
on `segment ℝ x y` and `gradient f` is `K`-Lipschitz on `segment ℝ x y` (`0 ≤ K`), then the
Gonzalez discrete gradient differs from the midpoint gradient by at most `(K / 4) * ‖y - x‖`. -/
theorem norm_gonzalezDiscreteGrad_sub_gradient_le {f : E → ℝ} {x y : E} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ u ∈ segment ℝ x y, DifferentiableAt ℝ f u)
    (hLip : ∀ u ∈ segment ℝ x y, ∀ w ∈ segment ℝ x y,
      ‖gradient f u - gradient f w‖ ≤ K * ‖u - w‖) :
    ‖gonzalezDiscreteGrad f x y - gradient f (thetaWeight (0 : ℝ) x y)‖ ≤
      (K / 4) * ‖y - x‖ := by
  set z := thetaWeight (0 : ℝ) x y
  set v := y - x
  set g := gradient f z
  by_cases hv : v = 0
  · have hxy : y = x := sub_eq_zero.mp hv
    subst hxy
    simp [z, v, g]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    -- Step 1: Place the midpoint `z` on `segment ℝ x y` and express the residual via FTC.
    have hz_mem : z ∈ segment ℝ x y := by
      have hz_eq : z = x + (1 / 2 : ℝ) • v := by
        dsimp only [z, v]
        rw [thetaWeight_zero]
        module
      rw [hz_eq]
      exact line_mem_segment ⟨by norm_num, by norm_num⟩
    let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • v) - g, v⟫_ℝ
    have hint_φ' : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
      (continuousOn_inner_gradient_sub hK hLip).intervalIntegrable_of_Icc zero_le_one
    have hftc : f y - f x - ⟪g, v⟫_ℝ = ∫ t in (0 : ℝ)..1, φ' t :=
      directional_residual_eq_integral hf hint_φ'
    -- Step 2: Bound the directional residual by integrating the Lipschitz estimate over `[0, 1]`.
    have hint_rhs :
        IntervalIntegrable (fun t : ℝ ↦ (K * ‖v‖ ^ 2) * |t - 1 / 2|) MeasureTheory.volume 0 1 :=
      (continuous_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const))).intervalIntegrable 0 1
    have habs_int : |f y - f x - ⟪g, v⟫_ℝ| ≤ (K / 4) * ‖v‖ ^ 2 := by
      rw [hftc]
      calc
        |∫ t in (0 : ℝ)..1, φ' t|
            ≤ ∫ t in (0 : ℝ)..1, |φ' t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, (K * ‖v‖ ^ 2) * |t - 1 / 2| := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_φ'.abs hint_rhs fun t ht ↦ ?_
          calc
            |φ' t| = |⟪gradient f (x + t • v) - g, v⟫_ℝ| := rfl
            _ ≤ ‖gradient f (x + t • v) - g‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ ≤ (K * ‖(x + t • v) - z‖) * ‖v‖ := by
              gcongr
              exact hLip _ (line_mem_segment ht) z hz_mem
            _ = (K * ‖v‖ ^ 2) * |t - 1 / 2| := by
              rw [line_sub_midpoint, norm_smul, Real.norm_eq_abs]
              ring
        _ = (K * ‖v‖ ^ 2) * ∫ t in (0 : ℝ)..1, |t - 1 / 2| :=
          intervalIntegral.integral_const_mul (K * ‖v‖ ^ 2) _
        _ = (K / 4) * ‖v‖ ^ 2 := by
          rw [intervalIntegral_abs_sub_half]
          ring
    -- Step 3: Divide out `‖v‖` from the rank-one correction term.
    rw [gonzalezDiscreteGrad_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg ‖v‖)]
    have hnorm_eq :
        (|f y - f x - ⟪g, v⟫_ℝ| / ‖v‖ ^ 2) * ‖v‖ = |f y - f x - ⟪g, v⟫_ℝ| / ‖v‖ := by
      have hvne : ‖v‖ ≠ 0 := hvpos.ne'
      field_simp
    rw [hnorm_eq, div_le_iff₀ hvpos]
    calc
      |f y - f x - ⟪g, v⟫_ℝ| ≤ (K / 4) * ‖v‖ ^ 2 := habs_int
      _ = (K / 4) * ‖v‖ * ‖v‖ := by ring

end GonzalezDiscreteGradient

section PartitionedGonzalezGradient

/-- Partitioned Gonzalez discrete gradient with respect to the first argument `q` of
`F : E₁ → E₂ → ℝ` across a step `(q₀, v₀) → (q₁, v₁)`. -/
@[expose] noncomputable def partitionedGonzalezGrad₁ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (F : E₁ → E₂ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) : E₁ :=
  (1 / 2 : ℝ) •
    (gonzalezDiscreteGrad (fun q ↦ F q v₀) q₀ q₁ +
      gonzalezDiscreteGrad (fun q ↦ F q v₁) q₀ q₁)

/-- Partitioned Gonzalez discrete gradient with respect to the second argument `v` of
`F : E₁ → E₂ → ℝ` across a step `(q₀, v₀) → (q₁, v₁)`. -/
@[expose] noncomputable def partitionedGonzalezGrad₂ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F : E₁ → E₂ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) : E₂ :=
  (1 / 2 : ℝ) •
    (gonzalezDiscreteGrad (F q₀) v₀ v₁ +
      gonzalezDiscreteGrad (F q₁) v₀ v₁)

/-- Definitional unfolding of `partitionedGonzalezGrad₁`. -/
lemma partitionedGonzalezGrad₁_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (F : E₁ → E₂ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    partitionedGonzalezGrad₁ F q₀ q₁ v₀ v₁ =
      (1 / 2 : ℝ) •
        (gonzalezDiscreteGrad (fun q ↦ F q v₀) q₀ q₁ +
          gonzalezDiscreteGrad (fun q ↦ F q v₁) q₀ q₁) :=
  rfl

/-- Definitional unfolding of `partitionedGonzalezGrad₂`. -/
lemma partitionedGonzalezGrad₂_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F : E₁ → E₂ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    partitionedGonzalezGrad₂ F q₀ q₁ v₀ v₁ =
      (1 / 2 : ℝ) •
        (gonzalezDiscreteGrad (F q₀) v₀ v₁ +
          gonzalezDiscreteGrad (F q₁) v₀ v₁) :=
  rfl

/-- Diagonal evaluation of `partitionedGonzalezGrad₁` recovers the partial gradient. -/
@[simp, grind =]
lemma partitionedGonzalezGrad₁_self {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (F : E₁ → E₂ → ℝ) (q : E₁) (v : E₂) :
    partitionedGonzalezGrad₁ F q q v v = gradient (fun q' ↦ F q' v) q := by
  simp [partitionedGonzalezGrad₁_def, ← two_smul ℝ, smul_smul]

/-- Diagonal evaluation of `partitionedGonzalezGrad₂` recovers the partial gradient. -/
@[simp, grind =]
lemma partitionedGonzalezGrad₂_self {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F : E₁ → E₂ → ℝ) (q : E₁) (v : E₂) :
    partitionedGonzalezGrad₂ F q q v v = gradient (F q) v := by
  simp [partitionedGonzalezGrad₂_def, ← two_smul ℝ, smul_smul]

/-- **Partitioned directionality property**: the sum of the inner products of the partitioned
Gonzalez discrete gradients with `q₁ - q₀` and `v₁ - v₀` equals `F q₁ v₁ - F q₀ v₀`. -/
@[simp, grind =]
theorem inner_partitionedGonzalezGrad_add {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F : E₁ → E₂ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    ⟪partitionedGonzalezGrad₁ F q₀ q₁ v₀ v₁, q₁ - q₀⟫_ℝ +
      ⟪partitionedGonzalezGrad₂ F q₀ q₁ v₀ v₁, v₁ - v₀⟫_ℝ =
      F q₁ v₁ - F q₀ v₀ := by
  rw [partitionedGonzalezGrad₁_def, partitionedGonzalezGrad₂_def,
    inner_smul_left, inner_add_left, inner_gonzalezDiscreteGrad_sub,
    inner_gonzalezDiscreteGrad_sub, inner_smul_left, inner_add_left,
    inner_gonzalezDiscreteGrad_sub, inner_gonzalezDiscreteGrad_sub]
  simp only [conj_trivial]
  ring

/-- Partitioned first discrete gradient of a separable kinetic-minus-potential Lagrangian
`L q v = T q v - V q`. -/
theorem partitionedGonzalezGrad₁_sub_potential {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    {T : E₁ → E₂ → ℝ} {V : E₁ → ℝ} {q₀ q₁ : E₁} {v₀ v₁ : E₂}
    (hT₀ : DifferentiableAt ℝ (fun q ↦ T q v₀) (thetaWeight (0 : ℝ) q₀ q₁))
    (hT₁ : DifferentiableAt ℝ (fun q ↦ T q v₁) (thetaWeight (0 : ℝ) q₀ q₁))
    (hV : DifferentiableAt ℝ V (thetaWeight (0 : ℝ) q₀ q₁)) :
    partitionedGonzalezGrad₁ (fun q v ↦ T q v - V q) q₀ q₁ v₀ v₁ =
      partitionedGonzalezGrad₁ T q₀ q₁ v₀ v₁ - gonzalezDiscreteGrad V q₀ q₁ := by
  rw [partitionedGonzalezGrad₁_def, partitionedGonzalezGrad₁_def,
    gonzalezDiscreteGrad_sub hT₀ hV, gonzalezDiscreteGrad_sub hT₁ hV]
  rw [show (gonzalezDiscreteGrad (fun q ↦ T q v₀) q₀ q₁ - gonzalezDiscreteGrad V q₀ q₁) +
      (gonzalezDiscreteGrad (fun q ↦ T q v₁) q₀ q₁ - gonzalezDiscreteGrad V q₀ q₁) =
      (gonzalezDiscreteGrad (fun q ↦ T q v₀) q₀ q₁ +
        gonzalezDiscreteGrad (fun q ↦ T q v₁) q₀ q₁) -
      (2 : ℝ) • gonzalezDiscreteGrad V q₀ q₁ by
    rw [two_smul]
    abel]
  rw [smul_sub, smul_smul]
  norm_num

/-- Partitioned second discrete gradient of a separable kinetic-minus-potential Lagrangian
`L q v = T q v - V q`. -/
theorem partitionedGonzalezGrad₂_sub_potential {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (T : E₁ → E₂ → ℝ) (V : E₁ → ℝ) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    partitionedGonzalezGrad₂ (fun q v ↦ T q v - V q) q₀ q₁ v₀ v₁ =
      partitionedGonzalezGrad₂ T q₀ q₁ v₀ v₁ := by
  simp only [partitionedGonzalezGrad₂_def, gonzalezDiscreteGrad_sub_const]

/-- **Configuration-dependent kinetic energy velocity discrete gradient**: for
`T q v = (1 / 2) * ⟪v, M q v⟫` with self-adjoint `M q : E₂ →L[ℝ] E₂`, the partitioned second
discrete gradient equals the midpoint average of `M q₀` and `M q₁` applied to
`thetaWeight 0 v₀ v₁`. -/
theorem partitionedGonzalezGrad₂_kinetic {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (M : E₁ → E₂ →L[ℝ] E₂) (hM : ∀ q, IsSelfAdjoint (M q)) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    partitionedGonzalezGrad₂ (fun q v ↦ (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ) q₀ q₁ v₀ v₁ =
      (1 / 2 : ℝ) • (M q₀ (thetaWeight (0 : ℝ) v₀ v₁) + M q₁ (thetaWeight (0 : ℝ) v₀ v₁)) := by
  rw [partitionedGonzalezGrad₂_def,
    gonzalezDiscreteGrad_quadratic (M q₀) (hM q₀) v₀ v₁,
    gonzalezDiscreteGrad_quadratic (M q₁) (hM q₁) v₀ v₁]

/-- **Constant mass matrix velocity discrete gradient**: when `M₀ : E₂ →L[ℝ] E₂` is independent of
configuration and self-adjoint, the partitioned second discrete gradient reduces to
`M₀ (thetaWeight 0 v₀ v₁)`. -/
theorem partitionedGonzalezGrad₂_constKinetic {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (M₀ : E₂ →L[ℝ] E₂) (hM₀ : IsSelfAdjoint M₀) (q₀ q₁ : E₁) (v₀ v₁ : E₂) :
    partitionedGonzalezGrad₂ (fun _ v ↦ (1 / 2 : ℝ) * ⟪v, M₀ v⟫_ℝ) q₀ q₁ v₀ v₁ =
      M₀ (thetaWeight (0 : ℝ) v₀ v₁) := by
  rw [partitionedGonzalezGrad₂_kinetic (fun _ ↦ M₀) (fun _ ↦ hM₀) q₀ q₁ v₀ v₁,
    ← two_smul ℝ, smul_smul]
  norm_num

end PartitionedGonzalezGradient

end PaperLib.NumericalAnalysis
