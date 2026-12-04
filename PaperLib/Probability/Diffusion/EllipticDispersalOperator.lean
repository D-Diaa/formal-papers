module

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Dispersal Operators, Formal Adjoints, and Rescaled Measure Convolutions

Second-order elliptic dispersal differential operators and formal adjoints on $\mathbb{R}^d$,
together with the lineage generator transformation, uniform strict ellipticity, Gaussian dispersal
jump kernels, and rescaled kernel convolutions against measures:

1. **Coordinate partials** (`euclidPartial`): directional Fréchet derivatives along
   `EuclideanSpace.single i 1`, algebraic/log rules, and equivalence with `coordPartial`.
2. **Elliptic and dispersal operators** (`ellipticSecondOrderOp`, `ellipticDispersalOp`): $C^2$
   linearity, symmetric product rule, and equivalence with `multivariateDiffusionGenerator`.
3. **Formal adjoints and lineage generator** (`ellipticSecondOrderAdjoint`,
   `ellipticDispersalAdjoint`, `lineageGeneratorOp`): adjoint Leibniz rule and drift-diffusion
   expansion `lineageGeneratorOp_eq_expanded`.
4. **Uniform strict ellipticity** (`IsUniformlyStrictlyElliptic`): positive identity witness and
   negative zero-matrix witness.
5. **Gaussian jump kernels and convolutions** (`gaussianDispersalKernel`, `gaussianJumpOp`,
   `rescaleKernel`, `measureKernelConv`): probability kernels, jump generators, and $L^\infty$
   convolution bounds.

## Main declarations

* `ProbabilityTheory.euclidPartial`, `ProbabilityTheory.euclidPartial_eq_coordPartial`.
* `ProbabilityTheory.ellipticSecondOrderOp`, `ProbabilityTheory.ellipticSecondOrderOp_mul`,
  `ProbabilityTheory.ellipticDispersalOp`,
  `ProbabilityTheory.ellipticDispersalOp_eq_multivariateDiffusionGenerator`.
* `ProbabilityTheory.ellipticSecondOrderAdjoint`,
  `ProbabilityTheory.ellipticSecondOrderAdjoint_mul`,
  `ProbabilityTheory.ellipticDispersalAdjoint`, `ProbabilityTheory.lineageGeneratorOp`,
  `ProbabilityTheory.lineageGeneratorOp_eq_expanded`,
  `ProbabilityTheory.lineageGeneratorOp_eq_expanded_log`.
* `ProbabilityTheory.IsUniformlyStrictlyElliptic`,
  `ProbabilityTheory.isUniformlyStrictlyElliptic_const_one`,
  `ProbabilityTheory.not_isUniformlyStrictlyElliptic_zero`.
* `ProbabilityTheory.gaussianDispersalKernel`, `ProbabilityTheory.gaussianJumpOp`,
  `ProbabilityTheory.rescaleKernel`, `ProbabilityTheory.measureKernelConv`,
  `ProbabilityTheory.abs_measureKernelConv_le`.
-/

public section

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff ENNReal NNReal

namespace ProbabilityTheory

variable {d : ℕ}

/-! ### 1. Euclidean Coordinate Partial Derivatives -/

section EuclidPartial

/-- Coordinate partial derivative $(\partial_i f)(x)$ on $\mathbb{R}^d$, defined as the Fréchet
derivative evaluated on the $i$-th standard basis vector `EuclideanSpace.single i 1`. -/
noncomputable def euclidPartial (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Function-level definitional equality for `ProbabilityTheory.euclidPartial`. -/
lemma euclidPartial_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclidPartial i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.euclidPartial`. -/
@[simp, grind =] lemma euclidPartial_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Every constant function on $\mathbb{R}^d$ has vanishing `ProbabilityTheory.euclidPartial`. -/
theorem euclidPartial_const (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i (fun _ ↦ c) x = 0 := by simp

/-- The identically zero function has vanishing `ProbabilityTheory.euclidPartial`. -/
theorem euclidPartial_zero (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by simp

/-- Additivity of `ProbabilityTheory.euclidPartial` at a point of Fréchet differentiability. -/
theorem euclidPartial_add (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    euclidPartial i (f + g) x = euclidPartial i f x + euclidPartial i g x := by
  simp only [euclidPartial_apply, fderiv_add hf hg, add_apply]

/-- Subtraction linearity of `ProbabilityTheory.euclidPartial` at a point of Fréchet
differentiability. -/
theorem euclidPartial_sub (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    euclidPartial i (f - g) x = euclidPartial i f x - euclidPartial i g x := by
  simp only [euclidPartial_apply, fderiv_sub hf hg, sub_apply]

/-- Negation homogeneity of `ProbabilityTheory.euclidPartial`. -/
theorem euclidPartial_neg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i (-f) x = -euclidPartial i f x := by
  simp only [euclidPartial_apply, fderiv_neg, neg_apply]

/-- Scalar multiplication homogeneity of `ProbabilityTheory.euclidPartial`. -/
theorem euclidPartial_const_mul (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i (fun y ↦ c * f y) x = c * euclidPartial i f x := by
  have hfun : (fun y ↦ c * f y) = c • f := rfl
  simp only [euclidPartial_apply, hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul]

/-- Leibniz product rule for `ProbabilityTheory.euclidPartial`. -/
theorem euclidPartial_mul (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    euclidPartial i (f * g) x = euclidPartial i f x * g x + f x * euclidPartial i g x := by
  simp only [euclidPartial_apply, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

private lemma euclidPartial_mul_fun (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    euclidPartial i (fun y ↦ f y * g y) x =
      euclidPartial i f x * g x + f x * euclidPartial i g x :=
  euclidPartial_mul i hf hg

/-- Logarithmic derivative formula for `ProbabilityTheory.euclidPartial` when `f x ≠ 0`. -/
theorem euclidPartial_log (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    euclidPartial i (fun y ↦ Real.log (f y)) x = euclidPartial i f x / f x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.log (f y))
      (ContinuousLinearMap.toSpanSingleton ℝ (f x)⁻¹ ∘L fderiv ℝ f x) x :=
    (Real.hasDerivAt_log hfx).hasFDerivAt.comp x hf.hasFDerivAt
  simp only [euclidPartial_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- Agreement between `ProbabilityTheory.euclidPartial` and `ProbabilityTheory.coordPartial`
under `WithLp.toLp 2`. -/
theorem euclidPartial_eq_coordPartial (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    euclidPartial i f x = coordPartial i (f ∘ WithLp.toLp 2) (WithLp.ofLp x) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have he_diff : DifferentiableAt ℝ e (WithLp.ofLp x) := e.differentiableAt
  have hcomp_diff : DifferentiableAt ℝ (f ∘ e) (WithLp.ofLp x) := hf.comp (WithLp.ofLp x) he_diff
  have hfe : (f ∘ WithLp.toLp 2) = f ∘ e := rfl
  rw [coordPartial_apply, hfe, hcomp_diff.lineDeriv_eq_fderiv,
    fderiv_comp (WithLp.ofLp x) (by simpa [e] using hf) he_diff,
    ContinuousLinearMap.comp_apply, e.fderiv, euclidPartial_apply]
  simp [e, EuclideanSpace.single]

private lemma contDiff_euclidPartial {m : ℕ∞} (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (euclidPartial i f) := by
  have hfun : euclidPartial i f =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ f x) := rfl
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right le_rfl)

private lemma differentiable_euclidPartial_of_contDiff_two (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (euclidPartial i f) :=
  (contDiff_euclidPartial (m := 1) i hf).differentiable one_ne_zero

end EuclidPartial

/-! ### 2. Second-Order Elliptic and Dispersal Operators -/

section EllipticOperators

section EllipticSecondOrderOp

variable (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Non-divergence second-order elliptic differential operator
$(D_C f)(x) = \sum_{i, j} C_{ij}(x) \partial_i \partial_j f(x)$ on $\mathbb{R}^d$. -/
noncomputable def ellipticSecondOrderOp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j, C x i j * euclidPartial i (euclidPartial j f) x

/-- Function-level definitional equality for `ProbabilityTheory.ellipticSecondOrderOp`. -/
lemma ellipticSecondOrderOp_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticSecondOrderOp C f =
      fun x ↦ ∑ i, ∑ j, C x i j * euclidPartial i (euclidPartial j f) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ellipticSecondOrderOp`. -/
@[simp, grind =] lemma ellipticSecondOrderOp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C f x =
      ∑ i, ∑ j, C x i j * euclidPartial i (euclidPartial j f) x := by rfl

/-- `ProbabilityTheory.ellipticSecondOrderOp` annihilates every constant observable. -/
theorem ellipticSecondOrderOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C (fun _ ↦ c) x = 0 := by
  have h1 : ∀ j : Fin d, euclidPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 :=
    fun j ↦ funext fun y ↦ euclidPartial_const j c y
  rw [ellipticSecondOrderOp_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [h1 j, euclidPartial_zero, mul_zero]

/-- `ProbabilityTheory.ellipticSecondOrderOp` maps the zero observable to zero. -/
theorem ellipticSecondOrderOp_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C 0 x = 0 := ellipticSecondOrderOp_const C 0 x

/-- Scalar homogeneity of `ProbabilityTheory.ellipticSecondOrderOp`. -/
theorem ellipticSecondOrderOp_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C (fun y ↦ c * f y) x = c * ellipticSecondOrderOp C f x := by
  have h1 : ∀ j : Fin d, euclidPartial j (fun y ↦ c * f y) = fun y ↦ c * euclidPartial j f y :=
    fun j ↦ funext fun y ↦ euclidPartial_const_mul j c f y
  simp only [ellipticSecondOrderOp_apply, h1, euclidPartial_const_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Negation homogeneity of `ProbabilityTheory.ellipticSecondOrderOp`. -/
theorem ellipticSecondOrderOp_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C (-f) x = -ellipticSecondOrderOp C f x := by
  have hneg : (-f : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (-1 : ℝ) * f y :=
    funext fun _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, ellipticSecondOrderOp_const_mul]; ring

/-- Additivity of `ProbabilityTheory.ellipticSecondOrderOp` on $C^2(\mathbb{R}^d)$ observables. -/
theorem ellipticSecondOrderOp_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C (f + g) x =
      ellipticSecondOrderOp C f x + ellipticSecondOrderOp C g x := by
  have h1 : ∀ j : Fin d, euclidPartial j (f + g) = euclidPartial j f + euclidPartial j g :=
    fun j ↦ funext fun y ↦
      euclidPartial_add j (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have h2 : ∀ i j : Fin d, euclidPartial i (euclidPartial j (f + g)) x =
      euclidPartial i (euclidPartial j f) x + euclidPartial i (euclidPartial j g) x :=
    fun i j ↦ by
      rw [h1 j]
      exact euclidPartial_add i (differentiable_euclidPartial_of_contDiff_two j hf x)
        (differentiable_euclidPartial_of_contDiff_two j hg x)
  simp only [ellipticSecondOrderOp_apply, h2, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `ProbabilityTheory.ellipticSecondOrderOp` on $C^2(\mathbb{R}^d)$. -/
theorem ellipticSecondOrderOp_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderOp C (f - g) x =
      ellipticSecondOrderOp C f x - ellipticSecondOrderOp C g x := by
  have hng : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, ellipticSecondOrderOp_add C hf hng x, ellipticSecondOrderOp_neg,
    sub_eq_add_neg]

end EllipticSecondOrderOp

private lemma euclidPartial_euclidPartial_mul (i j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial i (euclidPartial j (f * g)) x =
      euclidPartial i (euclidPartial j f) x * g x + euclidPartial j f x * euclidPartial i g x +
        euclidPartial i f x * euclidPartial j g x +
        f x * euclidPartial i (euclidPartial j g) x := by
  have hdf := hf.differentiable two_ne_zero
  have hdg := hg.differentiable two_ne_zero
  have h1 : euclidPartial j (f * g) = euclidPartial j f * g + f * euclidPartial j g :=
    funext fun y ↦ euclidPartial_mul j (hdf y) (hdg y)
  have hd_jf := differentiable_euclidPartial_of_contDiff_two j hf x
  have hd_jg := differentiable_euclidPartial_of_contDiff_two j hg x
  rw [h1, euclidPartial_add i (hd_jf.mul (hdg x)) ((hdf x).mul hd_jg),
    euclidPartial_mul i hd_jf (hdg x), euclidPartial_mul i (hdf x) hd_jg]
  ring

/-- Second-order Leibniz product rule for `ProbabilityTheory.ellipticSecondOrderOp` on $C^2$
observables when $C(x)$ is symmetric. -/
theorem ellipticSecondOrderOp_mul {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hC : (C x).IsSymm)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ellipticSecondOrderOp C (f * g) x =
      g x * ellipticSecondOrderOp C f x + f x * ellipticSecondOrderOp C g x +
        2 * ∑ i, ∑ j, C x i j * euclidPartial i f x * euclidPartial j g x := by
  simp only [ellipticSecondOrderOp_apply]
  have hterm : ∀ i j : Fin d, C x i j * euclidPartial i (euclidPartial j (f * g)) x =
      g x * (C x i j * euclidPartial i (euclidPartial j f) x) +
        f x * (C x i j * euclidPartial i (euclidPartial j g) x) +
        C x i j * euclidPartial j f x * euclidPartial i g x +
        C x i j * euclidPartial i f x * euclidPartial j g x := fun i j ↦ by
    rw [euclidPartial_euclidPartial_mul i j hf hg x]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ i, ∑ j, C x i j * euclidPartial j f x * euclidPartial i g x) =
      ∑ i, ∑ j, C x i j * euclidPartial i f x * euclidPartial j g x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hC.apply j i]
  rw [hswap]; ring

section EllipticDispersalOp

variable (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Second-order elliptic dispersal operator
$(L_{b,C} f)(x) = \sum_{i, j} C_{ij}(x) \partial_i \partial_j f(x) + \sum_i b_i(x) \partial_i f(x)$
on $\mathbb{R}^d$. -/
noncomputable def ellipticDispersalOp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ellipticSecondOrderOp C f x + ∑ i, b x i * euclidPartial i f x

/-- Function-level definitional equality for `ProbabilityTheory.ellipticDispersalOp`. -/
lemma ellipticDispersalOp_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticDispersalOp b C f =
      fun x ↦ ellipticSecondOrderOp C f x + ∑ i, b x i * euclidPartial i f x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ellipticDispersalOp`. -/
@[simp, grind =] lemma ellipticDispersalOp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C f x =
      ellipticSecondOrderOp C f x + ∑ i, b x i * euclidPartial i f x := by rfl

/-- `ProbabilityTheory.ellipticDispersalOp` annihilates every constant observable. -/
theorem ellipticDispersalOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C (fun _ ↦ c) x = 0 := by
  rw [ellipticDispersalOp_apply, ellipticSecondOrderOp_const, zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [euclidPartial_const, mul_zero]

/-- `ProbabilityTheory.ellipticDispersalOp` maps the zero observable to zero. -/
theorem ellipticDispersalOp_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C 0 x = 0 := ellipticDispersalOp_const b C 0 x

/-- Scalar homogeneity of `ProbabilityTheory.ellipticDispersalOp`. -/
theorem ellipticDispersalOp_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C (fun y ↦ c * f y) x = c * ellipticDispersalOp b C f x := by
  simp only [ellipticDispersalOp_apply, ellipticSecondOrderOp_const_mul, euclidPartial_const_mul]
  rw [mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Negation homogeneity of `ProbabilityTheory.ellipticDispersalOp`. -/
theorem ellipticDispersalOp_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C (-f) x = -ellipticDispersalOp b C f x := by
  have hneg : (-f : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (-1 : ℝ) * f y :=
    funext fun _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, ellipticDispersalOp_const_mul]; ring

/-- Additivity of `ProbabilityTheory.ellipticDispersalOp` on $C^2(\mathbb{R}^d)$ observables. -/
theorem ellipticDispersalOp_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C (f + g) x =
      ellipticDispersalOp b C f x + ellipticDispersalOp b C g x := by
  simp only [ellipticDispersalOp_apply, ellipticSecondOrderOp_add C hf hg x,
    euclidPartial_add _ (hf.differentiable two_ne_zero x) (hg.differentiable two_ne_zero x),
    mul_add, Finset.sum_add_distrib]
  ring

/-- Subtraction linearity of `ProbabilityTheory.ellipticDispersalOp` on $C^2(\mathbb{R}^d)$. -/
theorem ellipticDispersalOp_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C (f - g) x =
      ellipticDispersalOp b C f x - ellipticDispersalOp b C g x := by
  have hng : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, ellipticDispersalOp_add b C hf hng x, ellipticDispersalOp_neg,
    sub_eq_add_neg]

/-- Identification of `ProbabilityTheory.ellipticDispersalOp` with
`ProbabilityTheory.multivariateDiffusionGenerator` with covariance factor $2$ under
`WithLp.toLp 2`. -/
theorem ellipticDispersalOp_eq_multivariateDiffusionGenerator {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalOp b C f x =
      multivariateDiffusionGenerator (fun y i ↦ b (WithLp.toLp 2 y) i)
        (fun y ↦ (2 : ℝ) • C (WithLp.toLp 2 y)) (f ∘ WithLp.toLp 2) (WithLp.ofLp x) := by
  have hdf := hf.differentiable two_ne_zero
  have h1 : ∀ j : Fin d, (euclidPartial j f) ∘ WithLp.toLp 2 =
      coordPartial j (f ∘ WithLp.toLp 2) := fun j ↦ funext fun y ↦ by
    simpa using euclidPartial_eq_coordPartial j (hdf (WithLp.toLp 2 y))
  have h2 : ∀ i j : Fin d, euclidPartial i (euclidPartial j f) x =
      coordPartial i (coordPartial j (f ∘ WithLp.toLp 2)) (WithLp.ofLp x) := fun i j ↦ by
    rw [euclidPartial_eq_coordPartial i (differentiable_euclidPartial_of_contDiff_two j hf x),
      h1 j]
  have hx1 : ∀ i : Fin d, euclidPartial i f x =
      coordPartial i (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    fun i ↦ euclidPartial_eq_coordPartial i (hdf x)
  rw [ellipticDispersalOp_apply, ellipticSecondOrderOp_apply, multivariateDiffusionGenerator_apply]
  simp only [WithLp.toLp_ofLp, Matrix.smul_apply, smul_eq_mul, h2, hx1]
  rw [add_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end EllipticDispersalOp

end EllipticOperators

/-! ### 3. Formal Adjoints and Lineage Generator Expansion -/

section FormalAdjointsAndLineage

section EllipticSecondOrderAdjoint

variable (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Formal second-order adjoint operator
$(D_C^* f)(x) = \sum_{i, j} \partial_i \partial_j (C_{ij} f)(x)$ on $\mathbb{R}^d$. -/
noncomputable def ellipticSecondOrderAdjoint (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j, euclidPartial i (euclidPartial j (fun y ↦ C y i j * f y)) x

/-- Function-level definitional equality for `ProbabilityTheory.ellipticSecondOrderAdjoint`. -/
lemma ellipticSecondOrderAdjoint_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticSecondOrderAdjoint C f =
      fun x ↦ ∑ i, ∑ j, euclidPartial i (euclidPartial j (fun y ↦ C y i j * f y)) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ellipticSecondOrderAdjoint`. -/
@[simp, grind =] lemma ellipticSecondOrderAdjoint_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C f x =
      ∑ i, ∑ j, euclidPartial i (euclidPartial j (fun y ↦ C y i j * f y)) x := by rfl

/-- `ProbabilityTheory.ellipticSecondOrderAdjoint` maps the zero function to zero. -/
theorem ellipticSecondOrderAdjoint_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C 0 x = 0 := by
  have h0 : ∀ i j : Fin d, (fun y ↦ C y i j * (0 : EuclideanSpace ℝ (Fin d) → ℝ) y) = 0 :=
    fun _ _ ↦ funext fun _ ↦ mul_zero _
  have h1 : ∀ j : Fin d, euclidPartial j (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
    fun j ↦ funext fun y ↦ euclidPartial_zero j y
  rw [ellipticSecondOrderAdjoint_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [h0 i j, h1 j, euclidPartial_zero]

/-- Scalar homogeneity of `ProbabilityTheory.ellipticSecondOrderAdjoint`. -/
theorem ellipticSecondOrderAdjoint_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C (fun y ↦ c * f y) x =
      c * ellipticSecondOrderAdjoint C f x := by
  have hmul : ∀ i j : Fin d, (fun y ↦ C y i j * (c * f y)) = fun y ↦ c * (C y i j * f y) :=
    fun _ _ ↦ funext fun _ ↦ by ring
  have h1 : ∀ i j : Fin d, euclidPartial j (fun y ↦ c * (C y i j * f y)) =
      fun y ↦ c * euclidPartial j (fun z ↦ C z i j * f z) y :=
    fun i j ↦ funext fun y ↦ euclidPartial_const_mul j c _ y
  simp only [ellipticSecondOrderAdjoint_apply, hmul, h1, euclidPartial_const_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]

/-- Negation homogeneity of `ProbabilityTheory.ellipticSecondOrderAdjoint`. -/
theorem ellipticSecondOrderAdjoint_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C (-f) x = -ellipticSecondOrderAdjoint C f x := by
  have hneg : (-f : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (-1 : ℝ) * f y :=
    funext fun _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, ellipticSecondOrderAdjoint_const_mul]; ring

end EllipticSecondOrderAdjoint

/-- Additivity of `ProbabilityTheory.ellipticSecondOrderAdjoint` when $C, f, g$ are $C^2$. -/
theorem ellipticSecondOrderAdjoint_add {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j))
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C (f + g) x =
      ellipticSecondOrderAdjoint C f x + ellipticSecondOrderAdjoint C g x := by
  have hcf : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ C y i j * f y) := fun i j ↦ (hC i j).mul hf
  have hcg : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ C y i j * g y) := fun i j ↦ (hC i j).mul hg
  have h1 : ∀ i j : Fin d, euclidPartial j (fun y ↦ C y i j * (f + g) y) =
      euclidPartial j (fun y ↦ C y i j * f y) + euclidPartial j (fun y ↦ C y i j * g y) :=
    fun i j ↦ funext fun y ↦ by
      have heq : (fun z ↦ C z i j * (f + g) z) =
          (fun z ↦ C z i j * f z) + (fun z ↦ C z i j * g z) :=
        funext fun z ↦ mul_add (C z i j) (f z) (g z)
      rw [heq]
      exact euclidPartial_add j ((hcf i j).differentiable two_ne_zero y)
        ((hcg i j).differentiable two_ne_zero y)
  have h2 : ∀ i j : Fin d, euclidPartial i (euclidPartial j (fun y ↦ C y i j * (f + g) y)) x =
      euclidPartial i (euclidPartial j (fun y ↦ C y i j * f y)) x +
        euclidPartial i (euclidPartial j (fun y ↦ C y i j * g y)) x := fun i j ↦ by
    rw [h1 i j]
    exact euclidPartial_add i (differentiable_euclidPartial_of_contDiff_two j (hcf i j) x)
      (differentiable_euclidPartial_of_contDiff_two j (hcg i j) x)
  simp only [ellipticSecondOrderAdjoint_apply, h2, Finset.sum_add_distrib]

/-- Subtraction linearity of `ProbabilityTheory.ellipticSecondOrderAdjoint` on $C^2$ data. -/
theorem ellipticSecondOrderAdjoint_sub {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j))
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C (f - g) x =
      ellipticSecondOrderAdjoint C f x - ellipticSecondOrderAdjoint C g x := by
  have hng : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, ellipticSecondOrderAdjoint_add hC hf hng x,
    ellipticSecondOrderAdjoint_neg, sub_eq_add_neg]

/-- Second-order Leibniz product rule for `ProbabilityTheory.ellipticSecondOrderAdjoint` when $C$
is symmetric and $C, f, g \in C^2$:
$D_C^*(f g) = g \, D_C^* f + 2 f \sum_i (\sum_j \partial_j C_{ij}) \partial_i g
  + 2 \sum_{i, j} C_{ij} \partial_i f \, \partial_j g + f \, D_C g$. -/
theorem ellipticSecondOrderAdjoint_mul {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hC_symm : ∀ y, (C y).IsSymm)
    (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticSecondOrderAdjoint C (f * g) x =
      g x * ellipticSecondOrderAdjoint C f x +
        2 * f x * ∑ i, (∑ j, euclidPartial j (fun y ↦ C y i j) x) * euclidPartial i g x +
        2 * ∑ i, ∑ j, C x i j * euclidPartial i f x * euclidPartial j g x +
        f x * ellipticSecondOrderOp C g x := by
  have hcf : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ C y i j * f y) := fun i j ↦ (hC i j).mul hf
  have hc_diff : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ C y i j) :=
    fun i j ↦ (hC i j).differentiable two_ne_zero
  have hf_diff := hf.differentiable two_ne_zero
  have hterm : ∀ i j : Fin d, euclidPartial i (euclidPartial j (fun y ↦ C y i j * (f * g) y)) x =
      g x * euclidPartial i (euclidPartial j (fun y ↦ C y i j * f y)) x +
        f x * (C x i j * euclidPartial i (euclidPartial j g) x) +
        (euclidPartial j (fun y ↦ C y i j) x * f x * euclidPartial i g x +
          euclidPartial i (fun y ↦ C y i j) x * f x * euclidPartial j g x) +
        (C x i j * euclidPartial j f x * euclidPartial i g x +
          C x i j * euclidPartial i f x * euclidPartial j g x) := fun i j ↦ by
    have hmul : (fun y ↦ C y i j * (f * g) y) = (fun y ↦ C y i j * f y) * g :=
      funext fun y ↦ by simp only [Pi.mul_apply]; ring
    rw [hmul, euclidPartial_euclidPartial_mul i j (hcf i j) hg x,
      euclidPartial_mul_fun j (hc_diff i j x) (hf_diff x),
      euclidPartial_mul_fun i (hc_diff i j x) (hf_diff x)]
    ring
  have hswap1 : (∑ i, ∑ j, euclidPartial i (fun y ↦ C y i j) x * f x * euclidPartial j g x) =
      ∑ i, ∑ j, euclidPartial j (fun y ↦ C y i j) x * f x * euclidPartial i g x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun y ↦ C y j i) = fun y ↦ C y i j := funext fun y ↦ (hC_symm y).apply i j
    rw [heq]
  have hswap2 : (∑ i, ∑ j, C x i j * euclidPartial j f x * euclidPartial i g x) =
      ∑ i, ∑ j, C x i j * euclidPartial i f x * euclidPartial j g x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(hC_symm x).apply j i]
  simp only [ellipticSecondOrderAdjoint_apply, ellipticSecondOrderOp_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap1, hswap2]
  have hfactor : (∑ i, ∑ j, euclidPartial j (fun y ↦ C y i j) x * f x * euclidPartial i g x) =
      f x * ∑ i, (∑ j, euclidPartial j (fun y ↦ C y i j) x) * euclidPartial i g x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]; ring

section EllipticDispersalAdjoint

variable (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Formal adjoint of the elliptic dispersal operator:
$(L_{b,C}^* f)(x) = (D_C^* f)(x) - \sum_i \partial_i (f \, b_i)(x)$. -/
noncomputable def ellipticDispersalAdjoint (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ellipticSecondOrderAdjoint C f x - ∑ i, euclidPartial i (fun y ↦ f y * b y i) x

/-- Function-level definitional equality for `ProbabilityTheory.ellipticDispersalAdjoint`. -/
lemma ellipticDispersalAdjoint_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticDispersalAdjoint b C f =
      fun x ↦ ellipticSecondOrderAdjoint C f x -
        ∑ i, euclidPartial i (fun y ↦ f y * b y i) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ellipticDispersalAdjoint`. -/
@[simp, grind =] lemma ellipticDispersalAdjoint_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C f x =
      ellipticSecondOrderAdjoint C f x - ∑ i, euclidPartial i (fun y ↦ f y * b y i) x := by rfl

/-- `ProbabilityTheory.ellipticDispersalAdjoint` maps the zero function to zero. -/
theorem ellipticDispersalAdjoint_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C 0 x = 0 := by
  have h0 : ∀ i : Fin d, (fun y ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) y * b y i) = 0 :=
    fun _ ↦ funext fun _ ↦ zero_mul _
  rw [ellipticDispersalAdjoint_apply, ellipticSecondOrderAdjoint_zero_right, zero_sub]
  have hsum : (∑ i, euclidPartial i (fun y ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) y * b y i) x) =
      0 := Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, euclidPartial_zero]
  rw [hsum, neg_zero]

/-- Scalar homogeneity of `ProbabilityTheory.ellipticDispersalAdjoint`. -/
theorem ellipticDispersalAdjoint_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C (fun y ↦ c * f y) x = c * ellipticDispersalAdjoint b C f x := by
  have hmul : ∀ i : Fin d, (fun y ↦ (c * f y) * b y i) = fun y ↦ c * (f y * b y i) :=
    fun _ ↦ funext fun _ ↦ by ring
  simp only [ellipticDispersalAdjoint_apply, ellipticSecondOrderAdjoint_const_mul, hmul,
    euclidPartial_const_mul, ← Finset.mul_sum]
  ring

/-- Negation homogeneity of `ProbabilityTheory.ellipticDispersalAdjoint`. -/
theorem ellipticDispersalAdjoint_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C (-f) x = -ellipticDispersalAdjoint b C f x := by
  have hneg : (-f : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (-1 : ℝ) * f y :=
    funext fun _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, ellipticDispersalAdjoint_const_mul]; ring

end EllipticDispersalAdjoint

private lemma differentiable_coord_of_contDiff_two (i : Fin d)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 2 b) :
    Differentiable ℝ (fun y ↦ b y i) := by
  have heq : (fun y ↦ b y i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ b := rfl
  rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb).differentiable two_ne_zero

/-- Additivity of `ProbabilityTheory.ellipticDispersalAdjoint` when $b, C, f, g$ are $C^2$. -/
theorem ellipticDispersalAdjoint_add {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hb : ContDiff ℝ 2 b)
    (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C (f + g) x =
      ellipticDispersalAdjoint b C f x + ellipticDispersalAdjoint b C g x := by
  have hbf : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ f y * b y i) x := fun i ↦
    (hf.differentiable two_ne_zero x).mul (differentiable_coord_of_contDiff_two i hb x)
  have hbg : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ g y * b y i) x := fun i ↦
    (hg.differentiable two_ne_zero x).mul (differentiable_coord_of_contDiff_two i hb x)
  have hsum : ∀ i : Fin d, (fun y ↦ (f + g) y * b y i) =
      (fun y ↦ f y * b y i) + (fun y ↦ g y * b y i) := fun _ ↦ funext fun _ ↦ add_mul _ _ _
  simp only [ellipticDispersalAdjoint_apply, ellipticSecondOrderAdjoint_add hC hf hg x, hsum]
  have hdrift : (∑ i, euclidPartial i ((fun y ↦ f y * b y i) + (fun y ↦ g y * b y i)) x) =
      (∑ i, euclidPartial i (fun y ↦ f y * b y i) x) +
        ∑ i, euclidPartial i (fun y ↦ g y * b y i) x := by
    simp_rw [fun i ↦ euclidPartial_add i (hbf i) (hbg i), Finset.sum_add_distrib]
  rw [hdrift]; ring

/-- Subtraction linearity of `ProbabilityTheory.ellipticDispersalAdjoint` on $C^2$ data. -/
theorem ellipticDispersalAdjoint_sub {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hb : ContDiff ℝ 2 b)
    (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDispersalAdjoint b C (f - g) x =
      ellipticDispersalAdjoint b C f x - ellipticDispersalAdjoint b C g x := by
  have hng : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, ellipticDispersalAdjoint_add hb hC hf hng x,
    ellipticDispersalAdjoint_neg, sub_eq_add_neg]

section LineageGenerator

variable (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (r γ φ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Lineage generator operator obtained by conjugating `ProbabilityTheory.ellipticDispersalAdjoint`
with weight $\gamma \varphi$ and scaling by $r / \varphi$:
$(G f)(x) = \frac{r(x)}{\varphi(x)}\bigl(L_{b,C}^*(\gamma \varphi f)(x) -
f(x)\, L_{b,C}^*(\gamma \varphi)(x)\bigr)$. -/
noncomputable def lineageGeneratorOp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (r x / φ x) * (ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y * f y) x -
    f x * ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y) x)

/-- Function-level definitional equality for `ProbabilityTheory.lineageGeneratorOp`. -/
lemma lineageGeneratorOp_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    lineageGeneratorOp b C r γ φ f = fun x ↦
      (r x / φ x) * (ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y * f y) x -
        f x * ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y) x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lineageGeneratorOp`. -/
@[simp, grind =] lemma lineageGeneratorOp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ f x =
      (r x / φ x) * (ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y * f y) x -
        f x * ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y) x) := by rfl

/-- `ProbabilityTheory.lineageGeneratorOp` annihilates every constant observable. -/
theorem lineageGeneratorOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ (fun _ ↦ c) x = 0 := by
  have hmul : (fun y ↦ γ y * φ y * c) = fun y ↦ c * (γ y * φ y) := funext fun _ ↦ by ring
  rw [lineageGeneratorOp_apply, hmul, ellipticDispersalAdjoint_const_mul, sub_self, mul_zero]

/-- `ProbabilityTheory.lineageGeneratorOp` maps the zero observable to zero. -/
theorem lineageGeneratorOp_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ 0 x = 0 := lineageGeneratorOp_const b C r γ φ 0 x

/-- Scalar homogeneity of `ProbabilityTheory.lineageGeneratorOp`. -/
theorem lineageGeneratorOp_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ (fun y ↦ c * f y) x = c * lineageGeneratorOp b C r γ φ f x := by
  have hmul : (fun y ↦ γ y * φ y * (c * f y)) = fun y ↦ c * (γ y * φ y * f y) :=
    funext fun _ ↦ by ring
  rw [lineageGeneratorOp_apply, lineageGeneratorOp_apply, hmul, ellipticDispersalAdjoint_const_mul]
  ring

/-- Negation homogeneity of `ProbabilityTheory.lineageGeneratorOp`. -/
theorem lineageGeneratorOp_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ (-f) x = -lineageGeneratorOp b C r γ φ f x := by
  have hneg : (-f : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (-1 : ℝ) * f y :=
    funext fun _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, lineageGeneratorOp_const_mul]; ring

end LineageGenerator

/-- Additivity of `ProbabilityTheory.lineageGeneratorOp` on $C^2$ data. -/
theorem lineageGeneratorOp_add {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (r : EuclideanSpace ℝ (Fin d) → ℝ) {γ φ f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ContDiff ℝ 2 b) (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j))
    (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    lineageGeneratorOp b C r γ φ (f + g) x =
      lineageGeneratorOp b C r γ φ f x + lineageGeneratorOp b C r γ φ g x := by
  have hwf : ContDiff ℝ 2 (fun y ↦ γ y * φ y * f y) := (hγ.mul hφ).mul hf
  have hwg : ContDiff ℝ 2 (fun y ↦ γ y * φ y * g y) := (hγ.mul hφ).mul hg
  have hsum : (fun y ↦ γ y * φ y * (f + g) y) =
      (fun y ↦ γ y * φ y * f y) + (fun y ↦ γ y * φ y * g y) := funext fun _ ↦ mul_add _ _ _
  rw [lineageGeneratorOp_apply, lineageGeneratorOp_apply, lineageGeneratorOp_apply, hsum,
    ellipticDispersalAdjoint_add hb hC hwf hwg x, Pi.add_apply]
  ring

/-- Exact algebraic drift-diffusion expansion for `ProbabilityTheory.lineageGeneratorOp` under
$C^2$ regularity, symmetry of $C$, and $\gamma(x), \varphi(x) \ne 0$. -/
theorem lineageGeneratorOp_eq_expanded {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (r : EuclideanSpace ℝ (Fin d) → ℝ) {γ φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hC_symm : ∀ y, (C y).IsSymm)
    (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j)) (hb : ContDiff ℝ 2 b)
    (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f)
    (hγx : γ x ≠ 0) (hφx : φ x ≠ 0) :
    lineageGeneratorOp b C r γ φ f x =
      r x * γ x * (ellipticSecondOrderOp C f x +
        ∑ i, (-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
          2 * ∑ j, C x i j * (euclidPartial j (fun y ↦ γ y * φ y) x / (γ x * φ x))) *
          euclidPartial i f x) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ γ y * φ y
  have hw : ContDiff ℝ 2 w := hγ.mul hφ
  have hw_diff := hw.differentiable two_ne_zero
  have hf_diff := hf.differentiable two_ne_zero
  have hwx : w x ≠ 0 := mul_ne_zero hγx hφx
  have hwf_eq : (fun y ↦ γ y * φ y * f y) = w * f := rfl
  have hw_eq : (fun y ↦ γ y * φ y) = w := rfl
  have hwf_b : ∀ i : Fin d, (fun y ↦ γ y * φ y * f y * b y i) = fun y ↦ (w * f) y * b y i :=
    fun _ ↦ rfl
  have hw_b : ∀ i : Fin d, (fun y ↦ γ y * φ y * b y i) = fun y ↦ w y * b y i := fun _ ↦ rfl
  have hsub_drift : (∑ i, euclidPartial i (fun y ↦ (w * f) y * b y i) x) -
      f x * ∑ i, euclidPartial i (fun y ↦ w y * b y i) x =
      ∑ i, w x * b x i * euclidPartial i f x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwb : DifferentiableAt ℝ (fun y ↦ w y * b y i) x :=
      (hw_diff x).mul (differentiable_coord_of_contDiff_two i hb x)
    have hmul : (fun y ↦ (w * f) y * b y i) = fun y ↦ (w y * b y i) * f y :=
      funext fun y ↦ by simp only [Pi.mul_apply]; ring
    rw [hmul, euclidPartial_mul_fun i hwb (hf_diff x)]; ring
  have hswap : (∑ i, ∑ j, C x i j * euclidPartial i w x * euclidPartial j f x) =
      ∑ i, (∑ j, C x i j * euclidPartial j w x) * euclidPartial i f x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hC_symm x).apply j i]
  have hrhs : w x * ∑ i, (-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
        2 * ∑ j, C x i j * (euclidPartial j w x / w x)) * euclidPartial i f x =
      2 * w x * ∑ i, (∑ j, euclidPartial j (fun y ↦ C y i j) x) * euclidPartial i f x +
        2 * ∑ i, (∑ j, C x i j * euclidPartial j w x) * euclidPartial i f x -
        ∑ i, w x * b x i * euclidPartial i f x := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin d, w x * ((-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
          2 * ∑ j, C x i j * (euclidPartial j w x / w x)) * euclidPartial i f x) =
        2 * w x * ((∑ j, euclidPartial j (fun y ↦ C y i j) x) * euclidPartial i f x) +
          2 * ((∑ j, C x i j * euclidPartial j w x) * euclidPartial i f x) -
          w x * b x i * euclidPartial i f x := fun i ↦ by
      have hlog_w : w x * (∑ j, C x i j * (euclidPartial j w x / w x)) =
          ∑ j, C x i j * euclidPartial j w x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hwx]
      have hring : w x * ((-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
            2 * ∑ j, C x i j * (euclidPartial j w x / w x)) * euclidPartial i f x) =
          (-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x) * w x * euclidPartial i f x +
            2 * (w x * ∑ j, C x i j * (euclidPartial j w x / w x)) * euclidPartial i f x := by
        ring
      rw [hring, hlog_w]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff : ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y * f y) x -
      f x * ellipticDispersalAdjoint b C (fun y ↦ γ y * φ y) x =
      w x * (ellipticSecondOrderOp C f x +
        ∑ i, (-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
          2 * ∑ j, C x i j * (euclidPartial j w x / w x)) * euclidPartial i f x) := by
    rw [ellipticDispersalAdjoint_apply, ellipticDispersalAdjoint_apply, hwf_eq, hw_eq,
      ellipticSecondOrderAdjoint_mul hC_symm hC hw hf x, mul_add, hrhs]
    simp_rw [hwf_b, hw_b]
    have hrearr : ∀ A B C₁ D E F E' : ℝ,
        (F * A + B + C₁ + D - E) - F * (A - E') = D + B + C₁ - (E - F * E') :=
      fun _ _ _ _ _ _ _ ↦ by ring
    rw [hrearr, hsub_drift, hswap]; ring
  rw [lineageGeneratorOp_apply, hdiff]
  have hpre : (r x / φ x) * w x = r x * γ x := by dsimp only [w]; field_simp [hφx]
  rw [← mul_assoc, hpre]

/-- Logarithmic-potential form of `ProbabilityTheory.lineageGeneratorOp_eq_expanded` when
$0 < \gamma(x) \varphi(x)$. -/
theorem lineageGeneratorOp_eq_expanded_log {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (r : EuclideanSpace ℝ (Fin d) → ℝ) {γ φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hC_symm : ∀ y, (C y).IsSymm)
    (hC : ∀ i j, ContDiff ℝ 2 (fun y ↦ C y i j)) (hb : ContDiff ℝ 2 b)
    (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (hpos : 0 < γ x * φ x) :
    lineageGeneratorOp b C r γ φ f x =
      r x * γ x * (ellipticSecondOrderOp C f x +
        ∑ i, (-b x i + 2 * ∑ j, euclidPartial j (fun y ↦ C y i j) x +
          2 * ∑ j, C x i j * euclidPartial j (fun y ↦ Real.log (γ y * φ y)) x) *
          euclidPartial i f x) := by
  have hne : γ x * φ x ≠ 0 := hpos.ne'
  have hw_diff := (hγ.mul hφ).differentiable two_ne_zero x
  have hlog : ∀ j : Fin d, euclidPartial j (fun y ↦ Real.log (γ y * φ y)) x =
      euclidPartial j (fun y ↦ γ y * φ y) x / (γ x * φ x) :=
    fun j ↦ euclidPartial_log j hw_diff hne
  rw [lineageGeneratorOp_eq_expanded r hC_symm hC hb hγ hφ hf
    (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
  simp_rw [hlog]

end FormalAdjointsAndLineage

/-! ### 4. Uniform Strict Ellipticity -/

section UniformEllipticity

/-- Uniform strict ellipticity of $C : \mathbb{R}^d \to M_d(\mathbb{R})$: there exists
$\lambda > 0$ such that $y^\top C(x) y \ge \lambda$ for all $x \in \mathbb{R}^d$ and $\|y\| = 1$.
-/
def IsUniformlyStrictlyElliptic (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ x (y : EuclideanSpace ℝ (Fin d)), ‖y‖ = 1 →
    lam ≤ ∑ i, ∑ j, y i * C x i j * y j

/-- Definitional characterization of `ProbabilityTheory.IsUniformlyStrictlyElliptic`. -/
@[simp, grind =] lemma isUniformlyStrictlyElliptic_iff
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsUniformlyStrictlyElliptic C ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ x (y : EuclideanSpace ℝ (Fin d)), ‖y‖ = 1 →
        lam ≤ ∑ i, ∑ j, y i * C x i j * y j := by rfl

/-- Positive witness: the constant identity matrix field $C \equiv I_d$ is uniformly strictly
elliptic with $\lambda = 1$. -/
theorem isUniformlyStrictlyElliptic_const_one (d : ℕ) :
    IsUniformlyStrictlyElliptic
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨1, zero_lt_one, fun _ y hy ↦ ?_⟩
  have hinner : ∀ i : Fin d, (∑ j : Fin d, y i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * y j) =
      (y i) ^ 2 := fun i ↦ by simp [Matrix.one_apply, sq]
  simp_rw [hinner]
  rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]

/-- Negative witness: for $d \ge 1$, the zero matrix field $C \equiv 0$ is not uniformly strictly
elliptic. -/
theorem not_isUniformlyStrictlyElliptic_zero (hd : 0 < d) :
    ¬ IsUniformlyStrictlyElliptic
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) := by
  rintro ⟨lam, hlam, hbound⟩
  let y : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hle := hbound 0 y (by simp [y, PiLp.norm_single])
  simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hle
  linarith

end UniformEllipticity

/-! ### 5. Gaussian Dispersal Kernels and Rescaled Measure Convolutions -/

section GaussianDispersalAndConvolution

section GaussianDispersal

variable (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (θ : ℝ)

/-- Gaussian dispersal Markov kernel at rate $\theta$ with drift $b$ and covariance $S$:
multivariate Gaussian with mean $x + \theta^{-1} b(x)$ and covariance $\theta^{-1} S(x)$. -/
noncomputable def gaussianDispersalKernel (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (x + θ⁻¹ • b x) (θ⁻¹ • S x)

/-- Function-level definitional equality for `ProbabilityTheory.gaussianDispersalKernel`. -/
lemma gaussianDispersalKernel_def :
    gaussianDispersalKernel b S θ =
      fun x ↦ multivariateGaussian (x + θ⁻¹ • b x) (θ⁻¹ • S x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianDispersalKernel`. -/
@[simp, grind =] lemma gaussianDispersalKernel_apply (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDispersalKernel b S θ x = multivariateGaussian (x + θ⁻¹ • b x) (θ⁻¹ • S x) := by rfl

/-- Every `ProbabilityTheory.gaussianDispersalKernel` measure is a probability measure. -/
instance isProbabilityMeasure_gaussianDispersalKernel (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianDispersalKernel b S θ x) := by
  rw [gaussianDispersalKernel_apply]; infer_instance

/-- Pure-jump generator associated with `ProbabilityTheory.gaussianDispersalKernel`:
$(J_\theta f)(x) = \theta \int (f(y) - f(x)) \, K_\theta(x, \mathrm{d}y)$. -/
noncomputable def gaussianJumpOp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ * ∫ y, (f y - f x) ∂(gaussianDispersalKernel b S θ x)

/-- Function-level definitional equality for `ProbabilityTheory.gaussianJumpOp`. -/
lemma gaussianJumpOp_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussianJumpOp b S θ f =
      fun x ↦ θ * ∫ y, (f y - f x) ∂(gaussianDispersalKernel b S θ x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianJumpOp`. -/
@[simp, grind =] lemma gaussianJumpOp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianJumpOp b S θ f x = θ * ∫ y, (f y - f x) ∂(gaussianDispersalKernel b S θ x) := by rfl

/-- `ProbabilityTheory.gaussianJumpOp` annihilates every constant observable. -/
theorem gaussianJumpOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianJumpOp b S θ (fun _ ↦ c) x = 0 := by simp [gaussianJumpOp_apply]

/-- `ProbabilityTheory.gaussianJumpOp` maps the zero observable to zero. -/
theorem gaussianJumpOp_zero (x : EuclideanSpace ℝ (Fin d)) :
    gaussianJumpOp b S θ 0 x = 0 := gaussianJumpOp_const b S θ 0 x

end GaussianDispersal

section RescaledConvolution

section KernelOps

variable (ρ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- $L^1$-rescaled kernel $\rho_\varepsilon(x) = \varepsilon^{-d} \rho(\varepsilon^{-1} x)$ on
$\mathbb{R}^d$. -/
noncomputable def rescaleKernel (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε⁻¹ ^ d) * ρ (ε⁻¹ • x)

/-- Function-level definitional equality for `ProbabilityTheory.rescaleKernel`. -/
lemma rescaleKernel_def (ε : ℝ) :
    rescaleKernel ρ ε = fun x ↦ (ε⁻¹ ^ d) * ρ (ε⁻¹ • x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rescaleKernel`. -/
@[simp, grind =] lemma rescaleKernel_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaleKernel ρ ε x = (ε⁻¹ ^ d) * ρ (ε⁻¹ • x) := by rfl

/-- Rescaling at scale $\varepsilon = 1$ leaves the kernel unchanged. -/
theorem rescaleKernel_one (x : EuclideanSpace ℝ (Fin d)) :
    rescaleKernel ρ 1 x = ρ x := by simp [rescaleKernel_apply]

/-- Convolution $(\rho * \eta)(x) = \int \rho(x - y) \, \eta(\mathrm{d}y)$ of $\rho$ with a
measure $\eta$ on $\mathbb{R}^d$. -/
noncomputable def measureKernelConv (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, ρ (x - y) ∂η

/-- Function-level definitional equality for `ProbabilityTheory.measureKernelConv`. -/
lemma measureKernelConv_def (η : Measure (EuclideanSpace ℝ (Fin d))) :
    measureKernelConv ρ η = fun x ↦ ∫ y, ρ (x - y) ∂η := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.measureKernelConv`. -/
@[simp, grind =] lemma measureKernelConv_apply (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    measureKernelConv ρ η x = ∫ y, ρ (x - y) ∂η := by rfl

/-- Bridge expressing `ProbabilityTheory.measureKernelConv` via `ProbabilityTheory.measurePairing`.
-/
theorem measureKernelConv_eq_measurePairing (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    measureKernelConv ρ η x = measurePairing (fun y ↦ ρ (x - y)) η := by
  rw [measureKernelConv_apply, measurePairing_apply]

/-- Convolving any kernel with the zero measure gives zero. -/
theorem measureKernelConv_zero_measure (x : EuclideanSpace ℝ (Fin d)) :
    measureKernelConv ρ 0 x = 0 := by simp [measureKernelConv_apply]

/-- Convolution of a kernel against a Dirac mass evaluates the shifted kernel at the atom. -/
theorem measureKernelConv_dirac (x y : EuclideanSpace ℝ (Fin d)) :
    measureKernelConv ρ (Measure.dirac y) x = ρ (x - y) := by simp [measureKernelConv_apply]

/-- Homogeneity of `ProbabilityTheory.measureKernelConv` under `ℝ≥0∞`-scaling of the measure. -/
theorem measureKernelConv_smul_measure (c : ℝ≥0∞) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    measureKernelConv ρ (c • η) x = c.toReal * measureKernelConv ρ η x := by
  simp [measureKernelConv_apply, smul_eq_mul]

end KernelOps

/-- Convolving the identically zero kernel with any measure gives zero. -/
theorem measureKernelConv_zero_kernel (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : measureKernelConv 0 η x = 0 := by
  simp [measureKernelConv_apply]

/-- Nonnegativity of `ProbabilityTheory.measureKernelConv` for pointwise nonnegative kernels. -/
theorem measureKernelConv_nonneg {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ z, 0 ≤ ρ z)
    (η : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ measureKernelConv ρ η x := integral_nonneg fun y ↦ hρ (x - y)

/-- Additivity of `ProbabilityTheory.measureKernelConv` in the measure argument. -/
theorem measureKernelConv_add_measure {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η₁ η₂ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : Integrable (fun y ↦ ρ (x - y)) η₁) (h₂ : Integrable (fun y ↦ ρ (x - y)) η₂) :
    measureKernelConv ρ (η₁ + η₂) x =
      measureKernelConv ρ η₁ x + measureKernelConv ρ η₂ x := by
  rw [measureKernelConv_apply, measureKernelConv_apply, measureKernelConv_apply]
  exact integral_add_measure h₁ h₂

/-- $L^\infty$-total-mass bound: when $|\rho| \le M$ everywhere and $\eta$ is finite,
$|(\rho * \eta)(x)| \le M \, \eta(\mathbb{R}^d)$. -/
theorem abs_measureKernelConv_le {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hρ : ∀ z, |ρ z| ≤ M)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure η] (x : EuclideanSpace ℝ (Fin d)) :
    |measureKernelConv ρ η x| ≤ M * η.real Set.univ := by
  rw [measureKernelConv_apply]
  calc |∫ y, ρ (x - y) ∂η|
      = ‖∫ y, ρ (x - y) ∂η‖ := (Real.norm_eq_abs _).symm
    _ ≤ M * η.real Set.univ := norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hρ (x - y))

end RescaledConvolution

end GaussianDispersalAndConvolution

end ProbabilityTheory
