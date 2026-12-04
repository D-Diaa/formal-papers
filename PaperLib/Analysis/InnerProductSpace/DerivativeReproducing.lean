module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.ReproducingKernel.DerivativeKernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.PositiveDefinite.UniversalDifferentiable
import PaperLib.Analysis.ReproducingKernel.DerivativeEvaluation

/-!
# Derivative-Reproducing Kernels and Boundary Extensions in RKHS

Derivative-reproducing properties in real reproducing kernel Hilbert spaces (`RKHS`), covering
both first-order Fréchet differentiation of scalar RKHSs over arbitrary real normed spaces and
higher-order boundary derivative reproduction and bilinear kernel pairings for matrix-valued
RKHSs on Euclidean domains, formalized under standard Lean axioms:

1. **First-order Fréchet derivative-reproducing operator (`PaperLib.InnerProductSpace`)**:
   scalar kernel symmetry `kernel_symm_one`, Gram identity `inner_kerFun_eq_kernel_one`, continuous
   linear derivative-reproducing operator `derivKerCLM H x : E →L[ℝ] H`, Fréchet differentiability
   of the canonical feature map and every `f : H`, pointwise evaluation, mixed second-derivative
   Gram and squared-norm identities, sharp Cauchy–Schwarz derivative bounds, explicit
   `Function.uncurry κ` corollaries, and Gaussian coordinate derivative-representer norm identities
   on `EuclideanSpace ℝ (Fin d)`.
2. **Higher-order boundary derivative reproduction and bilinear kernel pairing**:
   extension of the interior derivative-reproducing identity `(D f)(x) = ⟪f, D K(·, x)⟫_ℝ` for
   `RKHS.VectorDiffOp d Q s` up to the boundary of `X ⊆ EuclideanSpace ℝ (Fin d)` whenever either
   `f` is `C^s` on `X` (with `UniqueDiffOn ℝ X`) or `X` is convex with nonempty interior, together
   with the bilinear kernel inner-product identity
   `⟪Dtilde.kerElem X K H x', D.kerElem X K H x⟫_ℝ = D.applyKernelPair X K Dtilde x' x` on
   `X × X`.

## Main definitions

* `PaperLib.InnerProductSpace.derivKerCLM`: first-order Fréchet derivative-reproducing operator
  `fderiv ℝ (fun y ↦ RKHS.kerFun H y 1) x : E →L[ℝ] H` of a real scalar RKHS over a real normed
  space `E`.

## Main results

* `PaperLib.InnerProductSpace.kernel_symm_one`,
  `PaperLib.InnerProductSpace.inner_kerFun_eq_kernel_one`,
  `PaperLib.InnerProductSpace.derivKerCLM_def`,
  `PaperLib.InnerProductSpace.hasFDerivAt_kerFun_one`,
  `PaperLib.InnerProductSpace.differentiableAt_kerFun_one`,
  `PaperLib.InnerProductSpace.differentiable_kerFun_one`: scalar kernel symmetry and Fréchet
  differentiability of the canonical feature map.
* `PaperLib.InnerProductSpace.hasFDerivAt_of_contDiff_kernel`,
  `PaperLib.InnerProductSpace.differentiable_of_contDiff_kernel`,
  `PaperLib.InnerProductSpace.fderiv_eq_innerSL_comp_derivKerCLM`,
  `PaperLib.InnerProductSpace.fderiv_apply_eq_inner_derivKerCLM`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_eq_fderiv_apply`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_kerFun_one`,
  `PaperLib.InnerProductSpace.inner_kerFun_one_derivKerCLM`,
  `PaperLib.InnerProductSpace.derivKerCLM_apply`,
  `PaperLib.InnerProductSpace.derivKerCLM_apply_symm`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_derivKerCLM`,
  `PaperLib.InnerProductSpace.norm_derivKerCLM_sq`,
  `PaperLib.InnerProductSpace.abs_fderiv_apply_le`,
  `PaperLib.InnerProductSpace.abs_fderiv_sub_le`,
  `PaperLib.InnerProductSpace.fderiv_derivKerCLM_self`: first-order derivative-reproducing
  identities, mixed-derivative Gram formulas, and sharp Cauchy–Schwarz bounds.
* `PaperLib.InnerProductSpace.contDiff_kernel_one_of_eq`,
  `PaperLib.InnerProductSpace.hasFDerivAt_kerFun_one_of_eq`,
  `PaperLib.InnerProductSpace.hasFDerivAt_of_contDiff_uncurry`,
  `PaperLib.InnerProductSpace.differentiable_of_contDiff_uncurry`,
  `PaperLib.InnerProductSpace.fderiv_apply_eq_inner_derivKerCLM_of_eq`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_eq_fderiv_apply_of_eq`,
  `PaperLib.InnerProductSpace.derivKerCLM_apply_of_eq`,
  `PaperLib.InnerProductSpace.derivKerCLM_apply_of_eq_symm`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_kerFun_one_of_eq`,
  `PaperLib.InnerProductSpace.inner_kerFun_one_derivKerCLM_of_eq`,
  `PaperLib.InnerProductSpace.inner_derivKerCLM_derivKerCLM_of_eq`,
  `PaperLib.InnerProductSpace.norm_derivKerCLM_sq_of_eq`,
  `PaperLib.InnerProductSpace.abs_fderiv_sub_le_of_eq`: explicit two-variable `Function.uncurry κ`
  corollaries.
* `PaperLib.InnerProductSpace.inner_derivKerCLM_gaussianKernel`,
  `PaperLib.InnerProductSpace.norm_derivKerCLM_gaussianKernel_single_sq`,
  `PaperLib.InnerProductSpace.norm_derivKerCLM_gaussianKernel_single_pos`,
  `PaperLib.InnerProductSpace.exists_norm_derivKerCLM_gaussianKernel_pos`: Gaussian native-space
  derivative Gram and sharpness formulas.
* `PaperLib.InnerProductSpace.VectorDiffOp.inner_kerElem_kerElem_interior`,
  `PaperLib.InnerProductSpace.VectorDiffOp.inner_kerElem_eq_of_contDiffOn`,
  `PaperLib.InnerProductSpace.contDiffOn_of_isMixedContDiffOn_of_convex`,
  `PaperLib.InnerProductSpace.VectorDiffOp.inner_kerElem_eq_of_convex`,
  `PaperLib.InnerProductSpace.VectorDiffOp.inner_kerElem_kerElem`: higher-order boundary
  regularity on convex domains and bilinear kernel pairing for matrix-valued RKHSs.

## References

* D.-X. Zhou, *Derivative reproducing properties for kernel methods in learning theory*,
  J. Comput. Appl. Math. **220** (2008), 456–463, `doi:10.1016/j.cam.2007.08.023`.
* I. Steinwart and A. Christmann, *Support Vector Machines*, Springer, New York, 2008,
  Lemma 4.34, `doi:10.1007/978-0-387-77242-4`.
* C. Carmeli, E. De Vito, A. Toigo, and V. Umanità, *Vector valued reproducing kernel Hilbert
  spaces and universality*, Anal. Appl. **8** (2010), 19–61, `doi:10.1142/s0219530510001503`.
* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, `doi:10.1007/978-1-4419-9096-9`.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, `doi:10.1017/cbo9781316219232`.
* S. Saitoh and Y. Sawano, *Theory of Reproducing Kernels and Applications*, Springer, 2016,
  `doi:10.1007/978-981-10-0530-5`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix ContDiff

namespace PaperLib.InnerProductSpace

/-! ### 1. Scalar Kernel Symmetry and the First-Order Derivative-Reproducing Operator -/

section ScalarSymmetry

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Symmetry `RKHS.kernel H a b 1 = RKHS.kernel H b a 1` of the scalar reproducing kernel of a
real-valued reproducing kernel Hilbert space `H`. -/
theorem kernel_symm_one (a b : X) : RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  have h := (RKHS.kernel_inner H a b (1 : ℝ) (1 : ℝ)).trans
    ((real_inner_comm _ _).trans (RKHS.kernel_inner H b a (1 : ℝ) (1 : ℝ)).symm)
  simpa using h

/-- Inner-product identity `⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H a b 1` for
the canonical feature vectors of a real scalar reproducing kernel Hilbert space `H`. -/
theorem inner_kerFun_eq_kernel_one (a b : X) :
    ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H a b 1 := by
  rw [kernel_symm_one a b]; simp

end ScalarSymmetry

section DerivKerDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order derivative-reproducing operator `derivKerCLM H x : E →L[ℝ] H` at `x : E`,
defined as the Fréchet derivative of the canonical feature map `y ↦ RKHS.kerFun H y 1` at `x`. -/
noncomputable def derivKerCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H E ℝ] (x : E) : E →L[ℝ] H :=
  fderiv ℝ (fun y : E ↦ RKHS.kerFun H y 1) x

/-- Definitional unfolding of `PaperLib.InnerProductSpace.derivKerCLM`. -/
theorem derivKerCLM_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H E ℝ] (x : E) :
    derivKerCLM H x = fderiv ℝ (fun y : E ↦ RKHS.kerFun H y 1) x := by rfl

end DerivKerDef

/-! ### 2. Fréchet Differentiability of the Canonical Feature Map -/

section FeatureDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

/-- **Fréchet differentiability of the canonical feature map**: if the scalar reproducing kernel
`(z, w) ↦ RKHS.kernel H z w 1` is $C^2$ on `E × E`, then `y ↦ RKHS.kerFun H y 1` is Fréchet
differentiable at every `x : E` with derivative `derivKerCLM H x`. -/
theorem hasFDerivAt_kerFun_one
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x : E) :
    HasFDerivAt (fun y : E ↦ RKHS.kerFun H y 1) (derivKerCLM H x) x := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ RKHS.kerFun H y 1) x :=
    (RKHS.contDiff_kerFun_one hκ).differentiable one_ne_zero x
  rw [derivKerCLM_def]
  exact hdiff.hasFDerivAt

/-- Pointwise differentiability of `y ↦ RKHS.kerFun H y 1` at `x : E` for a $C^2$ scalar kernel. -/
theorem differentiableAt_kerFun_one
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x : E) :
    DifferentiableAt ℝ (fun y : E ↦ RKHS.kerFun H y 1) x :=
  (hasFDerivAt_kerFun_one hκ x).differentiableAt

/-- Global Fréchet differentiability of `y ↦ RKHS.kerFun H y 1` on `E` for a $C^2$ scalar
reproducing kernel. -/
theorem differentiable_kerFun_one
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) :
    Differentiable ℝ (fun y : E ↦ RKHS.kerFun H y 1) :=
  fun x ↦ differentiableAt_kerFun_one hκ x

end FeatureDifferentiability

/-! ### 3. First-Order Derivative-Reproducing Identities and Stability Bounds -/

section FirstOrderReproducing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]

/-- **First-order Fréchet differentiability of RKHS functions**: if `(z, w) ↦ RKHS.kernel H z w 1`
is $C^2$ on `E × E`, then every `f : H` is Fréchet differentiable at every `x : E` with Fréchet
derivative `(innerSL ℝ f).comp (derivKerCLM H x)`. -/
theorem hasFDerivAt_of_contDiff_kernel
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) (x : E) :
    HasFDerivAt f ((innerSL ℝ f).comp (derivKerCLM H x)) x := by
  have hcomp := (innerSL ℝ f).hasFDerivAt.comp x (hasFDerivAt_kerFun_one hκ x)
  have hfeq : ((innerSL ℝ f) ∘ fun y : E ↦ RKHS.kerFun H y 1) = (f : E → ℝ) := by ext y; simp
  rwa [hfeq] at hcomp

/-- Every `f : H` in a real scalar reproducing kernel Hilbert space with a $C^2$ kernel is
Fréchet differentiable on `E`. -/
theorem differentiable_of_contDiff_kernel
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) :
    Differentiable ℝ (f : E → ℝ) :=
  fun x ↦ (hasFDerivAt_of_contDiff_kernel hκ f x).differentiableAt

/-- Operator-level derivative-reproducing formula `fderiv ℝ f x = (innerSL ℝ f) ∘L derivKerCLM H x`
for `f : H` when the scalar kernel is $C^2$. -/
theorem fderiv_eq_innerSL_comp_derivKerCLM
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) (x : E) :
    fderiv ℝ f x = (innerSL ℝ f).comp (derivKerCLM H x) :=
  (hasFDerivAt_of_contDiff_kernel hκ f x).fderiv

/-- **First-order derivative-reproducing property (right inner-product form)**: for a $C^2$ scalar
reproducing kernel, `fderiv ℝ f x v = ⟪f, derivKerCLM H x v⟫_ℝ` for all `f : H` and `x, v : E`. -/
theorem fderiv_apply_eq_inner_derivKerCLM
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) (x v : E) :
    fderiv ℝ f x v = ⟪f, derivKerCLM H x v⟫_ℝ := by
  rw [fderiv_eq_innerSL_comp_derivKerCLM hκ f x]; rfl

/-- **First-order derivative-reproducing property (left inner-product form)**: for a $C^2$ scalar
reproducing kernel, `⟪derivKerCLM H x v, f⟫_ℝ = fderiv ℝ f x v` for all `f : H` and `x, v : E`. -/
theorem inner_derivKerCLM_eq_fderiv_apply
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) (x v : E) :
    ⟪derivKerCLM H x v, f⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, fderiv_apply_eq_inner_derivKerCLM hκ f x v]

/-- Inner product of `derivKerCLM H x v` with the kernel section `RKHS.kerFun H z 1` equals the
second-slot directional derivative `fderiv ℝ (fun y ↦ RKHS.kernel H z y 1) x v`. -/
theorem inner_derivKerCLM_kerFun_one
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v z : E) :
    ⟪derivKerCLM H x v, RKHS.kerFun H z 1⟫_ℝ =
      fderiv ℝ (fun y : E ↦ RKHS.kernel H z y 1) x v := by
  rw [inner_derivKerCLM_eq_fderiv_apply hκ (RKHS.kerFun H z 1) x v]
  have hfun : (RKHS.kerFun H z 1 : E → ℝ) = fun y : E ↦ RKHS.kernel H z y 1 := by
    ext y; rw [RKHS.kerFun_apply, kernel_symm_one]
  rw [hfun]

/-- Symmetric inner-product identity `⟪RKHS.kerFun H z 1, derivKerCLM H x v⟫_ℝ =
fderiv ℝ (fun y ↦ RKHS.kernel H z y 1) x v`. -/
theorem inner_kerFun_one_derivKerCLM
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v z : E) :
    ⟪RKHS.kerFun H z 1, derivKerCLM H x v⟫_ℝ =
      fderiv ℝ (fun y : E ↦ RKHS.kernel H z y 1) x v := by
  rw [real_inner_comm, inner_derivKerCLM_kerFun_one hκ x v z]

/-- Pointwise evaluation formula
`(derivKerCLM H x v) z = fderiv ℝ (fun y ↦ RKHS.kernel H z y 1) x v`
for the derivative-reproducing element `derivKerCLM H x v : H`. -/
theorem derivKerCLM_apply
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v z : E) :
    (derivKerCLM H x v : E → ℝ) z = fderiv ℝ (fun y : E ↦ RKHS.kernel H z y 1) x v := by
  have hval : ⟪derivKerCLM H x v, RKHS.kerFun H z 1⟫_ℝ = (derivKerCLM H x v) z := by simp
  rw [← hval, inner_derivKerCLM_kerFun_one hκ x v z]

/-- Symmetric pointwise evaluation formula `(derivKerCLM H x v) z =
fderiv ℝ (fun y ↦ RKHS.kernel H y z 1) x v` in the first kernel argument. -/
theorem derivKerCLM_apply_symm
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v z : E) :
    (derivKerCLM H x v : E → ℝ) z = fderiv ℝ (fun y : E ↦ RKHS.kernel H y z 1) x v := by
  rw [derivKerCLM_apply hκ x v z]; congr 2; ext y; exact kernel_symm_one z y

/-- **Mixed second-derivative Gram identity**: for a $C^2$ scalar kernel, the inner product of
two derivative-reproducing elements `derivKerCLM H x u` and `derivKerCLM H y v` equals the mixed
directional derivative `fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ RKHS.kernel H z w 1) y v) x u`. -/
theorem inner_derivKerCLM_derivKerCLM
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x u y v : E) :
    ⟪derivKerCLM H x u, derivKerCLM H y v⟫_ℝ =
      fderiv ℝ (fun z : E ↦ fderiv ℝ (fun w : E ↦ RKHS.kernel H z w 1) y v) x u := by
  rw [inner_derivKerCLM_eq_fderiv_apply hκ (derivKerCLM H y v) x u]
  have hfun : (derivKerCLM H y v : E → ℝ) =
      fun z : E ↦ fderiv ℝ (fun w : E ↦ RKHS.kernel H z w 1) y v :=
    funext (derivKerCLM_apply hκ y v)
  rw [hfun]

/-- Squared-norm formula `‖derivKerCLM H x v‖ ^ 2 =
fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ RKHS.kernel H z w 1) x v) x v` for a $C^2$ scalar kernel. -/
theorem norm_derivKerCLM_sq
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v : E) :
    ‖derivKerCLM H x v‖ ^ 2 =
      fderiv ℝ (fun z : E ↦ fderiv ℝ (fun w : E ↦ RKHS.kernel H z w 1) x v) x v := by
  rw [← real_inner_self_eq_norm_sq, inner_derivKerCLM_derivKerCLM hκ x v x v]

/-- Pointwise directional-derivative bound `|fderiv ℝ f x v| ≤ ‖derivKerCLM H x v‖ * ‖f‖` for
`f : H` in a real scalar RKHS with a $C^2$ kernel. -/
theorem abs_fderiv_apply_le
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f : H) (x v : E) :
    |fderiv ℝ f x v| ≤ ‖derivKerCLM H x v‖ * ‖f‖ := by
  rw [← inner_derivKerCLM_eq_fderiv_apply hκ f x v]
  exact abs_real_inner_le_norm (derivKerCLM H x v) f

/-- Stability bound `|fderiv ℝ f x v - fderiv ℝ g x v| ≤ ‖derivKerCLM H x v‖ * ‖f - g‖` on
directional derivatives in a real scalar RKHS with a $C^2$ kernel. -/
theorem abs_fderiv_sub_le
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (f g : H) (x v : E) :
    |fderiv ℝ f x v - fderiv ℝ g x v| ≤ ‖derivKerCLM H x v‖ * ‖f - g‖ := by
  rw [← inner_derivKerCLM_eq_fderiv_apply hκ f x v,
    ← inner_derivKerCLM_eq_fderiv_apply hκ g x v, ← inner_sub_right]
  exact abs_real_inner_le_norm (derivKerCLM H x v) (f - g)

/-- Equality attainment in `abs_fderiv_apply_le`: evaluating the directional derivative of
`derivKerCLM H x v` at `x` along `v` achieves `‖derivKerCLM H x v‖ ^ 2`. -/
theorem fderiv_derivKerCLM_self
    (hκ : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1)) (x v : E) :
    fderiv ℝ (derivKerCLM H x v) x v = ‖derivKerCLM H x v‖ ^ 2 := by
  rw [← inner_derivKerCLM_eq_fderiv_apply hκ, real_inner_self_eq_norm_sq]

end FirstOrderReproducing

/-! ### 4. Explicit Two-Variable Scalar-Kernel Corollaries (`Function.uncurry κ`) -/

section UncurryCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
  {κ : E → E → ℝ}

/-- Transfer of $C^n$ regularity from `Function.uncurry κ` to `(z, w) ↦ RKHS.kernel H z w 1` when
`RKHS.kernel H x y 1 = κ x y` for all `x, y : E`. -/
theorem contDiff_kernel_one_of_eq {n : WithTop ℕ∞}
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ n (Function.uncurry κ)) :
    ContDiff ℝ n (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1) := by
  have heq : (fun p : E × E ↦ RKHS.kernel H p.1 p.2 1) = Function.uncurry κ := by
    ext ⟨x, y⟩; exact hκ_eq x y
  rwa [heq]

/-- Fréchet differentiability of `y ↦ RKHS.kerFun H y 1` from `RKHS.kernel H x y 1 = κ x y` and
`ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem hasFDerivAt_kerFun_one_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x : E) : HasFDerivAt (fun y : E ↦ RKHS.kerFun H y 1) (derivKerCLM H x) x :=
  hasFDerivAt_kerFun_one (contDiff_kernel_one_of_eq hκ_eq hκ) x

/-- Fréchet differentiability of `f : H` at `x : E` from `RKHS.kernel H x y 1 = κ x y` and
`ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem hasFDerivAt_of_contDiff_uncurry
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (f : H) (x : E) : HasFDerivAt f ((innerSL ℝ f).comp (derivKerCLM H x)) x :=
  hasFDerivAt_of_contDiff_kernel (contDiff_kernel_one_of_eq hκ_eq hκ) f x

/-- Global Fréchet differentiability of `f : H` from `RKHS.kernel H x y 1 = κ x y` and
`ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem differentiable_of_contDiff_uncurry
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (f : H) : Differentiable ℝ (f : E → ℝ) :=
  differentiable_of_contDiff_kernel (contDiff_kernel_one_of_eq hκ_eq hκ) f

/-- Right inner-product derivative-reproducing formula under `RKHS.kernel H x y 1 = κ x y` and
`ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem fderiv_apply_eq_inner_derivKerCLM_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (f : H) (x v : E) : fderiv ℝ f x v = ⟪f, derivKerCLM H x v⟫_ℝ :=
  fderiv_apply_eq_inner_derivKerCLM (contDiff_kernel_one_of_eq hκ_eq hκ) f x v

/-- Left inner-product derivative-reproducing formula under `RKHS.kernel H x y 1 = κ x y` and
`ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem inner_derivKerCLM_eq_fderiv_apply_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (f : H) (x v : E) : ⟪derivKerCLM H x v, f⟫_ℝ = fderiv ℝ f x v :=
  inner_derivKerCLM_eq_fderiv_apply (contDiff_kernel_one_of_eq hκ_eq hκ) f x v

/-- Pointwise evaluation `(derivKerCLM H x v) z = fderiv ℝ (κ z) x v` under
`RKHS.kernel H x y 1 = κ x y` and `ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem derivKerCLM_apply_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x v z : E) : (derivKerCLM H x v : E → ℝ) z = fderiv ℝ (κ z) x v := by
  rw [derivKerCLM_apply (contDiff_kernel_one_of_eq hκ_eq hκ) x v z]
  have hfun : (fun y : E ↦ RKHS.kernel H z y 1) = κ z := funext (hκ_eq z)
  rw [hfun]

/-- Symmetric pointwise evaluation `(derivKerCLM H x v) z = fderiv ℝ (fun y ↦ κ y z) x v` under
`RKHS.kernel H x y 1 = κ x y` and `ContDiff ℝ 2 (Function.uncurry κ)`. -/
theorem derivKerCLM_apply_of_eq_symm
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x v z : E) : (derivKerCLM H x v : E → ℝ) z = fderiv ℝ (fun y : E ↦ κ y z) x v := by
  rw [derivKerCLM_apply_symm (contDiff_kernel_one_of_eq hκ_eq hκ) x v z]
  have hfun : (fun y : E ↦ RKHS.kernel H y z 1) = fun y : E ↦ κ y z := funext fun y ↦ hκ_eq y z
  rw [hfun]

/-- Inner product `⟪derivKerCLM H x v, RKHS.kerFun H z 1⟫_ℝ = fderiv ℝ (κ z) x v` for an explicit
$C^2$ scalar kernel `κ`. -/
theorem inner_derivKerCLM_kerFun_one_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x v z : E) : ⟪derivKerCLM H x v, RKHS.kerFun H z 1⟫_ℝ = fderiv ℝ (κ z) x v := by
  rw [inner_derivKerCLM_kerFun_one (contDiff_kernel_one_of_eq hκ_eq hκ) x v z]
  have hfun : (fun y : E ↦ RKHS.kernel H z y 1) = κ z := funext (hκ_eq z)
  rw [hfun]

/-- Symmetric inner product `⟪RKHS.kerFun H z 1, derivKerCLM H x v⟫_ℝ = fderiv ℝ (κ z) x v` for an
explicit $C^2$ scalar kernel `κ`. -/
theorem inner_kerFun_one_derivKerCLM_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x v z : E) : ⟪RKHS.kerFun H z 1, derivKerCLM H x v⟫_ℝ = fderiv ℝ (κ z) x v := by
  rw [real_inner_comm, inner_derivKerCLM_kerFun_one_of_eq hκ_eq hκ x v z]

/-- Mixed directional-derivative Gram identity `⟪derivKerCLM H x u, derivKerCLM H y v⟫_ℝ =
fderiv ℝ (fun z ↦ fderiv ℝ (κ z) y v) x u` for an explicit $C^2$ scalar kernel `κ`. -/
theorem inner_derivKerCLM_derivKerCLM_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x u y v : E) : ⟪derivKerCLM H x u, derivKerCLM H y v⟫_ℝ =
      fderiv ℝ (fun z : E ↦ fderiv ℝ (κ z) y v) x u := by
  rw [inner_derivKerCLM_derivKerCLM (contDiff_kernel_one_of_eq hκ_eq hκ) x u y v]
  congr 2; ext z
  have hfun : (fun w : E ↦ RKHS.kernel H z w 1) = κ z := funext (hκ_eq z)
  rw [hfun]

/-- Squared-norm identity `‖derivKerCLM H x v‖ ^ 2 = fderiv ℝ (fun z ↦ fderiv ℝ (κ z) x v) x v`
for an explicit $C^2$ scalar kernel `κ`. -/
theorem norm_derivKerCLM_sq_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (x v : E) : ‖derivKerCLM H x v‖ ^ 2 = fderiv ℝ (fun z : E ↦ fderiv ℝ (κ z) x v) x v := by
  rw [← real_inner_self_eq_norm_sq, inner_derivKerCLM_derivKerCLM_of_eq hκ_eq hκ x v x v]

/-- Directional-derivative stability bound `|fderiv ℝ f x v - fderiv ℝ g x v| ≤
‖derivKerCLM H x v‖ * ‖f - g‖` for an explicit $C^2$ scalar kernel `κ`. -/
theorem abs_fderiv_sub_le_of_eq
    (hκ_eq : ∀ x y : E, RKHS.kernel H x y 1 = κ x y) (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (f g : H) (x v : E) : |fderiv ℝ f x v - fderiv ℝ g x v| ≤ ‖derivKerCLM H x v‖ * ‖f - g‖ :=
  abs_fderiv_sub_le (contDiff_kernel_one_of_eq hκ_eq hκ) f g x v

end UncurryCorollaries

/-! ### 5. Gaussian Kernel Derivative Gram Formulas and Sharpness -/

section GaussianSharpness

private lemma fderiv_gaussianKernel_snd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t : ℝ) (z y v : V) : fderiv ℝ (RadialBasis.gaussianKernel t z) y v =
      (2 * t * ⟪z - y, v⟫_ℝ) * RadialBasis.gaussianKernel t z y := by
  have hsub0 : HasFDerivAt (fun w : V ↦ z - w) ((0 : V →L[ℝ] V) - .id ℝ V) y :=
    (hasFDerivAt_const z y).sub (hasFDerivAt_id y)
  have hsub : HasFDerivAt (fun w : V ↦ z - w) (-ContinuousLinearMap.id ℝ V) y := by
    rwa [zero_sub] at hsub0
  have hexp := (hsub.norm_sq.const_mul (-t)).exp
  have hfun : RadialBasis.gaussianKernel t z = fun w : V ↦ Real.exp (-t * ‖z - w‖ ^ 2) :=
    funext (RadialBasis.gaussianKernel_def t z)
  rw [RadialBasis.gaussianKernel_def t z y, hfun, hexp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_neg_right, smul_eq_mul]; ring

private lemma fderiv_mixed_gaussianKernel_diag {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (t : ℝ) (x u v : V) :
    fderiv ℝ (fun z : V ↦ fderiv ℝ (RadialBasis.gaussianKernel t z) x v) x u =
      2 * t * ⟪u, v⟫_ℝ := by
  have hfun : (fun z : V ↦ fderiv ℝ (RadialBasis.gaussianKernel t z) x v) =
      fun z : V ↦ (2 * t * ⟪v, z - x⟫_ℝ) * RadialBasis.gaussianKernel t z x := by
    ext z; rw [fderiv_gaussianKernel_snd, real_inner_comm]
  have hsub0 : HasFDerivAt (fun z : V ↦ z - x) (ContinuousLinearMap.id ℝ V - 0) x :=
    (hasFDerivAt_id x).sub (hasFDerivAt_const x x)
  have hsub : HasFDerivAt (fun z : V ↦ z - x) (ContinuousLinearMap.id ℝ V) x := by
    rwa [sub_zero] at hsub0
  have hin0 : HasFDerivAt (fun z : V ↦ ⟪v, z - x⟫_ℝ) ((innerSL ℝ v).comp (.id ℝ V)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x hsub
  have hin : HasFDerivAt (fun z : V ↦ ⟪v, z - x⟫_ℝ) (innerSL ℝ v) x := by
    rwa [ContinuousLinearMap.comp_id] at hin0
  have hlin : HasFDerivAt (fun z : V ↦ 2 * t * ⟪v, z - x⟫_ℝ) ((2 * t) • innerSL ℝ v) x :=
    hin.const_mul (2 * t)
  have hg_diff : DifferentiableAt ℝ (fun z : V ↦ RadialBasis.gaussianKernel t z x) x :=
    ((RadialBasis.contDiff_uncurry_gaussianKernel (V := V) t 2).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  have hprod : HasFDerivAt
      (fun z : V ↦ (2 * t * ⟪v, z - x⟫_ℝ) * RadialBasis.gaussianKernel t z x)
      ((2 * t * ⟪v, x - x⟫_ℝ) • fderiv ℝ (fun z : V ↦ RadialBasis.gaussianKernel t z x) x +
        RadialBasis.gaussianKernel t x x • ((2 * t) • innerSL ℝ v)) x :=
    hlin.mul hg_diff.hasFDerivAt
  rw [hfun, hprod.fderiv]; simp [RadialBasis.gaussianKernel_self, real_inner_comm]

/-- Diagonal Gram identity for derivative-reproducing elements of the Gaussian kernel
`RadialBasis.gaussianKernel t` (`0 < t`) on any finite-dimensional real inner product space `V`:
`⟪derivKerCLM hk.KolmogorovSpace x u, derivKerCLM hk.KolmogorovSpace x v⟫_ℝ = 2 * t * ⟪u, v⟫_ℝ`. -/
theorem inner_derivKerCLM_gaussianKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {t : ℝ} (ht : 0 < t) (x u v : V) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := V) ht
    let _ : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    ⟪derivKerCLM hk.KolmogorovSpace x u, derivKerCLM hk.KolmogorovSpace x v⟫_ℝ =
      2 * t * ⟪u, v⟫_ℝ := by
  intro hk _
  rw [inner_derivKerCLM_derivKerCLM_of_eq (fun a b ↦ hk.rkhs_kernel_one a b)
    (RadialBasis.contDiff_uncurry_gaussianKernel t 2) x u x v]
  exact fderiv_mixed_gaussianKernel_diag t x u v

/-- **Gaussian coordinate derivative-representer norm formula**: on `EuclideanSpace ℝ (Fin d)` with
`0 < t`, the `i`-th coordinate derivative-reproducing element in the Kolmogorov native space of
`RadialBasis.gaussianKernel t` satisfies
`‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖ ^ 2 = 2 * t`. -/
theorem norm_derivKerCLM_gaussianKernel_single_sq {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    ‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖ ^ 2 = 2 * t := by
  intro hk _
  rw [← real_inner_self_eq_norm_sq]
  have h := inner_derivKerCLM_gaussianKernel ht x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
  dsimp only at h
  rw [h, EuclideanSpace.inner_single_left]; simp

/-- Strict positivity `0 < ‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖` of
coordinate derivative representers for `RadialBasis.gaussianKernel t` (`0 < t`). -/
theorem norm_derivKerCLM_gaussianKernel_single_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    0 < ‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖ := by
  intro hk _
  have hsq : ‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖ ^ 2 = 2 * t :=
    norm_derivKerCLM_gaussianKernel_single_sq ht x i
  have hnn : 0 ≤ ‖derivKerCLM hk.KolmogorovSpace x (EuclideanSpace.single i 1)‖ := norm_nonneg _
  nlinarith

/-- **Cauchy–Schwarz sharpness on `EuclideanSpace ℝ (Fin d)`** (`d ≥ 1`):
for `0 < t` and `e₀ = EuclideanSpace.single 0 1`, the Kolmogorov native space of
`RadialBasis.gaussianKernel t` has a strictly nonzero derivative representer
`g = derivKerCLM hk.KolmogorovSpace x e₀` with `‖g‖ ^ 2 = 2 * t > 0` attaining equality
`|fderiv ℝ g x e₀| = ‖derivKerCLM hk.KolmogorovSpace x e₀‖ * ‖g‖` in `abs_fderiv_apply_le`. -/
theorem exists_norm_derivKerCLM_gaussianKernel_pos (d : ℕ) [NeZero d] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    ‖derivKerCLM hk.KolmogorovSpace x e₀‖ ^ 2 = 2 * t ∧
      0 < ‖derivKerCLM hk.KolmogorovSpace x e₀‖ ∧
      |fderiv ℝ (derivKerCLM hk.KolmogorovSpace x e₀) x e₀| =
        ‖derivKerCLM hk.KolmogorovSpace x e₀‖ * ‖derivKerCLM hk.KolmogorovSpace x e₀‖ := by
  intro hk _ e₀
  have hκ : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.kernel hk.KolmogorovSpace p.1 p.2 1) :=
    contDiff_kernel_one_of_eq (fun a b ↦ hk.rkhs_kernel_one a b)
      (RadialBasis.contDiff_uncurry_gaussianKernel t 2)
  refine ⟨norm_derivKerCLM_gaussianKernel_single_sq ht x 0,
    norm_derivKerCLM_gaussianKernel_single_pos ht x 0, ?_⟩
  rw [fderiv_derivKerCLM_self hκ x e₀, abs_of_nonneg (sq_nonneg _), sq]

end GaussianSharpness

/-! ### 6. Higher-Order Boundary Extension on Convex Domains and Bilinear Kernel Pairing -/

section HigherOrderBoundary

open RKHS

private lemma continuousOn_finset_sum_helper {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] {ι : Type*}
    (s : Finset ι) {f : ι → E → F} {X : Set E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) X) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) X :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

/-- Inner product of derivative kernel representatives at `x' ∈ interior X` and `x ∈ X`. -/
theorem VectorDiffOp.inner_kerElem_kerElem_interior {d Q s : ℕ}
    (D Dtilde : RKHS.VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X ⊆ closure (interior X)) (hU : UniqueDiffOn ℝ X)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H)
    {x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ interior X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ⟪Dtilde.kerElem X K H x', D.kerElem X K H x⟫_ℝ =
      D.applyKernelPair X K Dtilde x' x := by
  rw [real_inner_comm,
    ← Dtilde.inner_kerElem_eq_interior hX hK hRep (D.kerElem X K H x) hx',
    D.applyKernelPair_eq_apply_applyKernelLeft hK hU Dtilde (interior_subset hx') hx]
  refine Dtilde.apply_congr (fun z hz ↦ ?_) (interior_subset hx')
  rw [extendByZero_of_mem _ _ hz, D.coe_kerElem_apply hX hK hRep hx ⟨z, hz⟩]

/-- Derivative reproducing identity `(D f)(x) = ⟪f, D K(·, x)⟫_ℝ` at every point `x ∈ X`
whenever `f` extends to a `C^s` function on `X` and `UniqueDiffOn ℝ X`. -/
theorem VectorDiffOp.inner_kerElem_eq_of_contDiffOn {d Q s : ℕ} (D : RKHS.VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X ⊆ closure (interior X)) (hU : UniqueDiffOn ℝ X)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H)
    {f : H} (hf : ContDiffOn ℝ s (fun z ↦ RKHS.extendByZero X (fun y ↦ f y) z) X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    D.apply X (fun z ↦ RKHS.extendByZero X (fun y ↦ f y) z) x =
      ⟪f, D.kerElem X K H x⟫_ℝ := by
  have hcont_lhs : ContinuousOn
      (fun z ↦ D.apply X (fun w ↦ extendByZero X (fun y ↦ f y) w) z) X := by
    simp only [RKHS.VectorDiffOp.apply_def, ScalarDiffOp.apply_def, Finsupp.sum]
    refine continuousOn_finset_sum_helper Finset.univ fun q _ ↦ ?_
    refine ContinuousOn.const_smul ?_ (D.beta q)
    refine continuousOn_finset_sum_helper (D.ops q).coeff.support fun r _ ↦ ?_
    refine ContinuousOn.const_smul ?_ ((D.ops q).coeff r)
    have hfq : ContDiffOn ℝ (0 + ∑ p : Fin d, r.1 p : ℕ)
        (fun z ↦ (extendByZero X (fun y ↦ f y) z) q) X :=
      ((coordProj Q q).contDiff.comp_contDiffOn hf).of_le
        (by norm_cast; simpa using r.2)
    exact (hfq.multiPartialDerivWithin r.1 hU).continuousOn
  have hcont_rhs : ContinuousOn (fun z ↦ ⟪f, D.kerElem X K H z⟫_ℝ) X :=
    (continuous_const.inner continuous_id).comp_continuousOn (D.continuousOn_kerElem hX hK hRep)
  exact eqOn_of_eqOn_interior hX hcont_lhs hcont_rhs
    (fun z hz ↦ D.inner_kerElem_eq_interior hX hK hRep f hz) hx

private lemma hasFDerivWithinAt_of_convex_interior_fderiv {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ X) (hne : (interior X).Nonempty)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ContinuousOn h X) (hG_cont : ∀ p : Fin d, ContinuousOn (G p) X)
    (hfderiv_int : ∀ z ∈ interior X,
      HasFDerivAt h (∑ p : Fin d, (coordProj d p).smulRight (G p z)) z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    HasFDerivWithinAt h (∑ p : Fin d, (coordProj d p).smulRight (G p x)) X x := by
  have hX : X ⊆ closure (interior X) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  by_cases hd0 : d = 0
  · subst hd0
    rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨1, zero_lt_one, fun {y} _ _ ↦ ?_⟩
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    simpa [sub_self, norm_zero, dist_self] using hε
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hex_δ : ∀ p : Fin d, ∃ δ > 0, ∀ z ∈ X, dist z x < δ → |G p z - G p x| < ε / (d + 1) := by
    intro p
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp (hG_cont p) x hx (ε / (d + 1)) (by positivity)
    exact ⟨δ, hδ_pos, fun z hz hdist ↦ by simpa [Real.dist_eq] using hδ z hz hdist⟩
  choose δ hδ_pos hδ_bound using hex_δ
  let δmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos⟩⟩) δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p
  refine ⟨δmin / 2, half_pos hδmin_pos, fun {y} hy hdist_yx ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx
    simpa [sub_self, norm_zero, dist_self] using hε
  have hne_yx : y ≠ x := hyx
  obtain ⟨x₀, hx₀⟩ := hne
  let xt : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • x₀
  let yt : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • y + t • x₀
  have hxt_int : ∀ t ∈ Ioo (0 : ℝ) 1, xt t ∈ interior X := by
    intro t ht
    refine hconv.openSegment_closure_interior_subset_interior (subset_closure hx) hx₀ ?_
    exact ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hyt_int : ∀ t ∈ Ioo (0 : ℝ) 1, yt t ∈ interior X := by
    intro t ht
    refine hconv.openSegment_closure_interior_subset_interior (subset_closure hy) hx₀ ?_
    exact ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  let C : ℝ := dist x₀ x + dist x₀ y + 1
  have hC_pos : 0 < C := by positivity
  let τ : ℝ := min 1 ((δmin / 4) / C)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hbound_t : ∀ t ∈ Ioo (0 : ℝ) τ,
      |h (yt t) - h (xt t) - (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (yt t - xt t)| ≤
        ((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖yt t - xt t‖ := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht_small : t < (δmin / 4) / C := lt_of_lt_of_le ht.2 (min_le_right _ _)
    let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ (1 - θ) • xt t + θ • yt t
    have hseg_int : ∀ θ ∈ Icc (0 : ℝ) 1, seg θ ∈ interior X := by
      intro θ hθ
      have hsub : (1 - θ) • xt t + θ • yt t ∈ interior X :=
        hconv.interior (hxt_int t ht01) (hyt_int t ht01)
          (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
      exact hsub
    have hseg_deriv : ∀ θ : ℝ, HasDerivAt seg (yt t - xt t) θ := by
      intro θ
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • xt t + s • yt t)
          ((-1 : ℝ) • xt t + (1 : ℝ) • yt t) θ :=
        (((hasDerivAt_id θ).const_sub (1 : ℝ)).smul_const (xt t)).add
          ((hasDerivAt_id θ).smul_const (yt t))
      convert h1 using 1
      module
    have hφ_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (h ∘ seg)
          ((∑ p : Fin d, (coordProj d p).smulRight (G p (seg θ))) (yt t - xt t)) θ := by
      intro θ hθ
      exact (hfderiv_int (seg θ) (hseg_int θ hθ)).comp_hasDerivAt θ (hseg_deriv θ)
    have hφ_cont : ContinuousOn (h ∘ seg) (Icc 0 1) :=
      fun θ hθ ↦ (hφ_deriv θ hθ).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
      exists_hasDerivAt_eq_slope (h ∘ seg) _ zero_lt_one hφ_cont
        (fun θ hθ ↦ hφ_deriv θ (Ioo_subset_Icc_self hθ))
    have hseg0 : seg 0 = xt t := by simp [seg]
    have hseg1 : seg 1 = yt t := by simp [seg]
    rw [Function.comp_apply, Function.comp_apply, hseg1, hseg0, sub_zero, div_one] at hθ_eq
    have hdist_seg : dist (seg θ) x < δmin := by
      have hdiff_xt : xt t - x = t • (x₀ - x) := by dsimp [xt]; module
      have hdiff_yt : yt t - y = t • (x₀ - y) := by dsimp [yt]; module
      have hxt_x : dist (xt t) x < δmin / 4 := by
        rw [dist_eq_norm, hdiff_xt, norm_smul, Real.norm_eq_abs, abs_of_pos ht01.1, ← dist_eq_norm]
        have hlt1 : t * C < δmin / 4 := (lt_div_iff₀ hC_pos).mp ht_small
        have hle1 : dist x₀ x ≤ C := by dsimp [C]; linarith [dist_nonneg (x := x₀) (y := y)]
        nlinarith [ht01.1]
      have hyt_y : dist (yt t) y < δmin / 4 := by
        rw [dist_eq_norm, hdiff_yt, norm_smul, Real.norm_eq_abs, abs_of_pos ht01.1, ← dist_eq_norm]
        have hlt1 : t * C < δmin / 4 := (lt_div_iff₀ hC_pos).mp ht_small
        have hle1 : dist x₀ y ≤ C := by dsimp [C]; linarith [dist_nonneg (x := x₀) (y := x)]
        nlinarith [ht01.1]
      have hseg_decomp : seg θ - x = (1 - θ) • (xt t - x) + θ • ((yt t - y) + (y - x)) := by
        dsimp [seg]
        module
      rw [dist_eq_norm, hseg_decomp]
      calc ‖(1 - θ) • (xt t - x) + θ • ((yt t - y) + (y - x))‖
          ≤ ‖(1 - θ) • (xt t - x)‖ + ‖θ • ((yt t - y) + (y - x))‖ := norm_add_le _ _
        _ = (1 - θ) * dist (xt t) x + θ * ‖(yt t - y) + (y - x)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hθ_mem.2.le), abs_of_pos hθ_mem.1, ← dist_eq_norm]
        _ ≤ (1 - θ) * dist (xt t) x + θ * (dist (yt t) y + dist y x) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hθ_mem.1.le)
            simpa [dist_eq_norm] using norm_add_le (yt t - y) (y - x)
        _ < (1 - θ) * (δmin / 4) + θ * (δmin / 4 + δmin / 2) := by
            have h1 : (1 - θ) * dist (xt t) x ≤ (1 - θ) * (δmin / 4) :=
              mul_le_mul_of_nonneg_left hxt_x.le (sub_nonneg.mpr hθ_mem.2.le)
            have h2 : θ * (dist (yt t) y + dist y x) < θ * (δmin / 4 + δmin / 2) :=
              mul_lt_mul_of_pos_left (add_lt_add hyt_y hdist_yx) hθ_mem.1
            linarith
        _ ≤ δmin := by nlinarith [hθ_mem.1, hθ_mem.2]
    rw [← hθ_eq, ← sub_apply]
    simp only [FunLike.coe_sub, FunLike.coe_sum, Finset.sum_apply,
      Pi.sub_apply, ContinuousLinearMap.smulRight_apply, coordProj_apply, smul_eq_mul,
      ← mul_sub, ← Finset.sum_sub_distrib]
    calc |∑ p : Fin d, (yt t - xt t) p * (G p (seg θ) - G p x)|
        ≤ ∑ p : Fin d, |(yt t - xt t) p * (G p (seg θ) - G p x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin d, ‖yt t - xt t‖ * (ε / (d + 1)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul]
          have hvp : |(yt t - xt t) p| ≤ ‖yt t - xt t‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (yt t - xt t) p
          have hδp : dist (seg θ) x < δ p :=
            lt_of_lt_of_le hdist_seg (Finset.inf'_le δ (Finset.mem_univ p))
          have hGp : |G p (seg θ) - G p x| ≤ ε / (d + 1) :=
            (hδ_bound p _ (interior_subset (hseg_int θ (Ioo_subset_Icc_self hθ_mem))) hδp).le
          exact mul_le_mul hvp hGp (abs_nonneg _) (norm_nonneg _)
      _ = ((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖yt t - xt t‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  let s_seq : ℕ → ℝ := fun n ↦ τ / (n + 2)
  have hs_mem : ∀ n, s_seq n ∈ Ioo (0 : ℝ) τ := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hs_tend : Tendsto s_seq atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := τ)).mul
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop
    simpa [s_seq, div_eq_mul_inv] using h
  have hxt_tend : Tendsto (fun n ↦ xt (s_seq n)) atTop (𝓝 x) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_tend).smul
      (tendsto_const_nhds (x := x))).add (hs_tend.smul (tendsto_const_nhds (x := x₀)))
    simpa [xt] using h
  have hyt_tend : Tendsto (fun n ↦ yt (s_seq n)) atTop (𝓝 y) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_tend).smul
      (tendsto_const_nhds (x := y))).add (hs_tend.smul (tendsto_const_nhds (x := x₀)))
    simpa [yt] using h
  have hh_xt : Tendsto (fun n ↦ h (xt (s_seq n))) atTop (𝓝 (h x)) :=
    (hh_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt_tend
        (Filter.Eventually.of_forall fun n ↦ interior_subset
          (hxt_int (s_seq n) ⟨(hs_mem n).1, lt_of_lt_of_le (hs_mem n).2 (min_le_left _ _)⟩)))
  have hh_yt : Tendsto (fun n ↦ h (yt (s_seq n))) atTop (𝓝 (h y)) :=
    (hh_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyt_tend
        (Filter.Eventually.of_forall fun n ↦ interior_subset
          (hyt_int (s_seq n) ⟨(hs_mem n).1, lt_of_lt_of_le (hs_mem n).2 (min_le_left _ _)⟩)))
  have hlim_lhs : Tendsto (fun n ↦
      |h (yt (s_seq n)) - h (xt (s_seq n)) -
        (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (yt (s_seq n) - xt (s_seq n))|)
      atTop (𝓝 |h y - h x - (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (y - x)|) :=
    ((hh_yt.sub hh_xt).sub
      ((ContinuousLinearMap.continuous _).tendsto _ |>.comp (hyt_tend.sub hxt_tend))).abs
  have hlim_rhs : Tendsto (fun n ↦
      ((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖yt (s_seq n) - xt (s_seq n)‖)
      atTop (𝓝 (((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖y - x‖)) :=
    tendsto_const_nhds.mul (hyt_tend.sub hxt_tend).norm
  have hle_limit : |h y - h x - (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (y - x)| ≤
      ((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖y - x‖ :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.of_forall fun n ↦ hbound_t (s_seq n) (hs_mem n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_yx)
  have hd_lt : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  calc ‖y - x‖⁻¹ * |h y - h x - (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (y - x)|
      ≤ ‖y - x‖⁻¹ * (((d : ℝ) / ((d : ℝ) + 1) * ε) * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hle_limit (inv_nonneg.mpr hyx_pos.le)
    _ = (d : ℝ) / ((d : ℝ) + 1) * ε := by field_simp [hyx_pos.ne']
    _ < ε := by simpa using mul_lt_mul_of_pos_right hd_lt hε

private lemma multiPartialDerivWithin_interior_eq_inner_derivKerVec {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H) (f : H) (q : Fin Q)
    {r : Fin d → ℕ} (hr : ∑ p : Fin d, r p ≤ s)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ interior X) :
    multiPartialDerivWithin X r (fun y ↦ extendByZero X (fun u : X ↦ f u q) y) z =
      ⟪f, derivKerVec X K H r q z⟫_ℝ := by
  let Dop : RKHS.VectorDiffOp d Q s :=
    { beta := Pi.single q 1
      ops := fun _ ↦ ⟨Finsupp.single ⟨r, hr⟩ 1⟩ }
  have hid := Dop.inner_kerElem_eq_interior hX hK hRep f hz
  simp only [Dop, RKHS.VectorDiffOp.apply_def, RKHS.VectorDiffOp.kerElem_def,
    ScalarDiffOp.apply_def, Pi.single_apply,
    ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finsupp.sum_single_index] at hid
  have hcongr : EqOn (fun y ↦ (extendByZero X (fun u : X ↦ f u) y) q)
      (fun y ↦ extendByZero X (fun u : X ↦ f u q) y) X := by
    intro y hy
    dsimp only
    rw [extendByZero_of_mem X (fun u : X ↦ f u) hy,
      extendByZero_of_mem X (fun u : X ↦ f u q) hy]
  rwa [multiPartialDerivWithin_congr X hcongr r (interior_subset hz)] at hid

/-- On a convex set `X` with nonempty interior, every `f : H` in an RKHS representing a mixed
`C^(s,s)` matrix kernel `K` extends to a `C^s` function on all of `X` (including `frontier X`). -/
theorem contDiffOn_of_isMixedContDiffOn_of_convex {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ X) (hne : (interior X).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H) (f : H) :
    ContDiffOn ℝ s (fun z ↦ RKHS.extendByZero X (fun y ↦ f y) z) X := by
  classical
  have hX : X ⊆ closure (interior X) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hU : UniqueDiffOn ℝ X := uniqueDiffOn_convex hconv hne
  have hind : ∀ (k : ℕ), k ≤ s → ∀ (q : Fin Q),
      ContDiffOn ℝ k (fun z ↦ extendByZero X (fun y ↦ f y q) z) X ∧
      ∀ (r : Fin d → ℕ), (∑ p : Fin d, r p) ≤ k → ∀ x ∈ X,
        multiPartialDerivWithin X r (fun z ↦ extendByZero X (fun y ↦ f y q) z) x =
          ⟪f, derivKerVec X K H r q x⟫_ℝ := by
    intro k
    induction k with
    | zero =>
      intro _ q
      let gq : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ extendByZero X (fun y ↦ f y q) z
      have hcont_gq : ContinuousOn gq X := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hrest : X.domRestrict gq = fun y : X ↦ f y q := by
          ext y
          exact extendByZero_of_mem X (fun y : X ↦ f y q) y.2
        rw [hrest]
        exact (coordProj Q q).continuous.comp
          (continuous_coe_of_isMatrixKernelRepresentation hK hRep f)
      refine ⟨contDiffOn_zero.mpr hcont_gq, fun r hr x hx ↦ ?_⟩
      have hr0 : r = 0 := by
        ext p
        exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hr) p (Finset.mem_univ p)
      subst hr0
      simp only [multiPartialDerivWithin_zero]
      rw [extendByZero_of_mem _ _ hx, derivKerVec_zero hRep q hx, RKHS.inner_kerFun,
        ← EuclideanSpace.inner_basisFun_real (Fin Q) _ q, EuclideanSpace.basisFun_apply]
    | succ k ih =>
      intro hk q
      let gq : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ extendByZero X (fun y ↦ f y q) z
      have h_ih := ih (Nat.le_of_succ_le hk) q
      have h_c1 : ∀ (r : Fin d → ℕ), (∑ p : Fin d, r p) ≤ k →
          ContDiffOn ℝ 1 (multiPartialDerivWithin X r gq) X := by
        intro r hr
        have hr_s : ∑ p : Fin d, r p ≤ s := by omega
        have hr_succ_s : ∀ p : Fin d, ∑ i : Fin d, (r + Pi.single p 1 : Fin d → ℕ) i ≤ s := by
          intro p
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
            Finset.mem_univ, ↓reduceIte]
          omega
        have hh_cont : ContinuousOn (multiPartialDerivWithin X r gq) X := by
          refine ContinuousOn.congr
            (((continuous_const (y := f)).inner continuous_id).comp_continuousOn
              (continuousOn_derivKerVec hX hK hRep hr_s q)) ?_
          intro x hx
          exact h_ih.2 r hr x hx
        have hG_cont : ∀ p : Fin d,
            ContinuousOn (fun z ↦ ⟪f, derivKerVec X K H (r + Pi.single p 1) q z⟫_ℝ) X :=
          fun p ↦ (continuous_const.inner continuous_id).comp_continuousOn
            (continuousOn_derivKerVec hX hK hRep (hr_succ_s p) q)
        have hfderiv_int : ∀ z ∈ interior X,
            HasFDerivAt (multiPartialDerivWithin X r gq)
              (∑ p : Fin d, (coordProj d p).smulRight
                ⟪f, derivKerVec X K H (r + Pi.single p 1) q z⟫_ℝ) z := by
          intro z hz
          have hev : multiPartialDerivWithin X r gq =ᶠ[𝓝 z]
              multiPartialDerivWithin (interior X) r gq :=
            eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)
              (fun w hw ↦ (multiPartialDerivWithin_interior_eq_of_mem_interior r gq hw).symm)
          rw [hev.hasFDerivAt_iff]
          refine hasFDerivAt_of_continuousOn_partialDeriv isOpen_interior ?_
            (fun p ↦ (hG_cont p).mono interior_subset) hz
          intro p w hw
          have hcd_int : ContDiffOn ℝ s gq (interior X) := by
            have heq : EqOn gq (fun y ↦ (extendByZero X (fun u : X ↦ f u) y) q) (interior X) := by
              intro y hy
              dsimp [gq]
              rw [extendByZero_of_mem X (fun u : X ↦ f u q) (interior_subset hy),
                extendByZero_of_mem X (fun u : X ↦ f u) (interior_subset hy)]
            exact ((coordProj Q q).contDiff.comp_contDiffOn
              (contDiffOn_interior_of_isMixedContDiffOn hX hK hRep f)).congr heq
          have hcd_m : ContDiffOn ℝ (1 + ∑ i : Fin d, r i : ℕ) gq (interior X) :=
            hcd_int.of_le (by norm_cast; omega)
          have hdiff_m : DifferentiableAt ℝ (multiPartialDerivWithin (interior X) r gq) w := by
            have hcd1 :
                ContDiffOn ℝ 1 (multiPartialDerivWithin (interior X) r gq) (interior X) :=
              hcd_m.multiPartialDerivWithin r isOpen_interior.uniqueDiffOn
            exact (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hw)
          have hl := hasDerivAt_line_of_fderivWithin (X := interior X) (t₀ := 0)
            (by simpa [isOpen_interior.interior_eq] using hw) (by simpa using hdiff_m)
            (v := EuclideanSpace.single p 1)
          rw [zero_smul, add_zero, ← partialDerivWithin_def,
            partialDerivWithin_multiPartialDerivWithin_comm_open isOpen_interior p r hcd_m hw,
            multiPartialDerivWithin_interior_eq_of_mem_interior (r + Pi.single p 1) gq hw] at hl
          have hrep_p := multiPartialDerivWithin_interior_eq_inner_derivKerVec
            hX hK hRep f q (hr_succ_s p) hw
          change multiPartialDerivWithin X (r + Pi.single p 1) gq w = _ at hrep_p
          rwa [hrep_p] at hl
        have hfd_X : ∀ x ∈ X, HasFDerivWithinAt (multiPartialDerivWithin X r gq)
            (∑ p : Fin d, (coordProj d p).smulRight
              ⟪f, derivKerVec X K H (r + Pi.single p 1) q x⟫_ℝ) X x :=
          fun x hx ↦ hasFDerivWithinAt_of_convex_interior_fderiv hconv hne hh_cont hG_cont
            hfderiv_int hx
        rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU]
        refine ⟨fun x hx ↦ (hfd_X x hx).differentiableWithinAt,
          fun hω ↦ absurd hω (by decide), contDiffOn_zero.mpr ?_⟩
        have hfd_eq : EqOn (fderivWithin ℝ (multiPartialDerivWithin X r gq) X)
            (fun x ↦ ∑ p : Fin d, (coordProj d p).smulRight
              ⟪f, derivKerVec X K H (r + Pi.single p 1) q x⟫_ℝ) X :=
          fun x hx ↦ (hfd_X x hx).fderivWithin (hU x hx)
        refine ContinuousOn.congr ?_ hfd_eq
        exact ContDiffOn.continuousOn (ContDiffOn.sum fun p _ ↦
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
            (coordProj d p)).contDiff.comp_contDiffOn
            (contDiffOn_zero.mpr (hG_cont p))))
      have hback : ∀ (j : ℕ), j ≤ k → ∀ (r : Fin d → ℕ), (∑ p : Fin d, r p) ≤ k - j →
          ContDiffOn ℝ (j + 1 : ℕ) (multiPartialDerivWithin X r gq) X := by
        intro j
        induction j with
        | zero =>
          intro _ r hr
          exact h_c1 r (by omega)
        | succ j ihj =>
          intro hj r hr
          have hr_k : ∑ p : Fin d, r p ≤ k := by omega
          have h1 : ContDiffOn ℝ 1 (multiPartialDerivWithin X r gq) X := h_c1 r hr_k
          refine contDiffOn_succ_of_partialDerivWithin (h1.differentiableOn one_ne_zero) ?_
          intro p
          let r' : Fin d → ℕ := r + Pi.single p 1
          have hr'_j : ∑ i : Fin d, r' i ≤ k - j := by
            simp only [r', Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
              Finset.mem_univ, ↓reduceIte]
            omega
          have hcd_r' : ContDiffOn ℝ (j + 1 : ℕ) (multiPartialDerivWithin X r' gq) X :=
            ihj (Nat.le_of_succ_le hj) r' hr'_j
          have heq_p : EqOn (partialDerivWithin X p (multiPartialDerivWithin X r gq))
              (multiPartialDerivWithin X r' gq) X := by
            have hcont_lhs : ContinuousOn
                (partialDerivWithin X p (multiPartialDerivWithin X r gq)) X := by
              have hfd := (contDiffOn_succ_iff_fderivWithin hU).mp
                (by simpa using h1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ X)
              exact (contDiffOn_zero.mp hfd.2.2).clm_apply continuousOn_const
            refine eqOn_of_eqOn_interior hX hcont_lhs hcd_r'.continuousOn ?_
            intro z hz
            have hev : multiPartialDerivWithin X r gq =ᶠ[𝓝 z]
                multiPartialDerivWithin (interior X) r gq :=
              eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)
                (fun w hw ↦ (multiPartialDerivWithin_interior_eq_of_mem_interior r gq hw).symm)
            rw [partialDerivWithin_of_mem_interior p _ hz, hev.fderiv_eq,
              ← partialDerivWithin_of_mem_interior (X := interior X) p _
                (by rwa [isOpen_interior.interior_eq])]
            have hcd_int : ContDiffOn ℝ s gq (interior X) := by
              have heq : EqOn gq (fun y ↦ (extendByZero X (fun u : X ↦ f u) y) q) (interior X) := by
                intro y hy
                dsimp [gq]
                rw [extendByZero_of_mem X (fun u : X ↦ f u q) (interior_subset hy),
                  extendByZero_of_mem X (fun u : X ↦ f u) (interior_subset hy)]
              exact ((coordProj Q q).contDiff.comp_contDiffOn
                (contDiffOn_interior_of_isMixedContDiffOn hX hK hRep f)).congr heq
            have hcd_m : ContDiffOn ℝ (1 + ∑ i : Fin d, r i : ℕ) gq (interior X) :=
              hcd_int.of_le (by norm_cast; omega)
            rw [partialDerivWithin_multiPartialDerivWithin_comm_open isOpen_interior p r hcd_m hz,
              multiPartialDerivWithin_interior_eq_of_mem_interior r' gq hz]
          exact hcd_r'.congr heq_p
      have hcd_gq : ContDiffOn ℝ (k + 1 : ℕ) gq X := by
        simpa [multiPartialDerivWithin_zero] using hback k le_rfl 0 (by simp)
      refine ⟨hcd_gq, ?_⟩
      intro r hr x hx
      have hr_s : ∑ p : Fin d, r p ≤ s := by omega
      have hcd_r : ContDiffOn ℝ (0 + ∑ p : Fin d, r p : ℕ) gq X :=
        hcd_gq.of_le (by norm_cast; omega)
      have hcont_lhs : ContinuousOn (multiPartialDerivWithin X r gq) X :=
        (hcd_r.multiPartialDerivWithin r hU).continuousOn
      have hcont_rhs : ContinuousOn (fun z ↦ ⟪f, derivKerVec X K H r q z⟫_ℝ) X :=
        (continuous_const.inner continuous_id).comp_continuousOn
          (continuousOn_derivKerVec hX hK hRep hr_s q)
      refine eqOn_of_eqOn_interior hX hcont_lhs hcont_rhs ?_ hx
      intro z hz
      exact multiPartialDerivWithin_interior_eq_inner_derivKerVec hX hK hRep f q hr_s hz
  have hcomp : ∀ q : Fin Q,
      ContDiffOn ℝ s (fun z ↦ (extendByZero X (fun y ↦ f y) z) q) X := by
    intro q
    have heq : EqOn (fun z ↦ (extendByZero X (fun y ↦ f y) z) q)
        (fun z ↦ extendByZero X (fun y : X ↦ (f y) q) z) X := by
      intro z hz
      dsimp only
      rw [extendByZero_of_mem X (fun y : X ↦ f y) hz,
        extendByZero_of_mem X (fun y : X ↦ (f y) q) hz]
    exact (hind s le_rfl q).1.congr heq
  have heq_sum : EqOn (fun z ↦ extendByZero X (fun y ↦ f y) z)
      (fun z ↦ ∑ q : Fin Q, ((extendByZero X (fun y ↦ f y) z) q) •
        EuclideanSpace.single q (1 : ℝ)) X :=
    fun z _ ↦ eq_sum_single_euclideanSpace (extendByZero X (fun y ↦ f y) z)
  exact (ContDiffOn.sum fun q _ ↦ (hcomp q).smul contDiffOn_const).congr heq_sum

/-- Derivative reproducing identity `(D f)(x) = ⟪f, D K(·, x)⟫_ℝ` at every point `x ∈ X`
(including boundary points) when `X` is convex with nonempty interior. -/
theorem VectorDiffOp.inner_kerElem_eq_of_convex {d Q s : ℕ} (D : RKHS.VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ X) (hne : (interior X).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H)
    (f : H) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    D.apply X (fun z ↦ RKHS.extendByZero X (fun y ↦ f y) z) x =
      ⟪f, D.kerElem X K H x⟫_ℝ := by
  have hX : X ⊆ closure (interior X) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  exact VectorDiffOp.inner_kerElem_eq_of_contDiffOn D hX (uniqueDiffOn_convex hconv hne) hK hRep
    (contDiffOn_of_isMixedContDiffOn_of_convex hconv hne hK hRep f) hx

/-- Bilinear kernel inner product identity
`⟪Dtilde.kerElem X K H x', D.kerElem X K H x⟫_ℝ = D.applyKernelPair X K Dtilde x' x`
for all `x', x ∈ X` (including boundary points) when `X ⊆ closure (interior X)` and
`UniqueDiffOn ℝ X`. -/
theorem VectorDiffOp.inner_kerElem_kerElem {d Q s : ℕ}
    (D Dtilde : RKHS.VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X ⊆ closure (interior X)) (hU : UniqueDiffOn ℝ X)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : RKHS.IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : RKHS.IsMatrixKernelRepresentation X K H)
    {x' x : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ X) (hx : x ∈ X) :
    ⟪Dtilde.kerElem X K H x', D.kerElem X K H x⟫_ℝ =
      D.applyKernelPair X K Dtilde x' x := by
  have hcont_lhs : ContinuousOn
      (fun z ↦ ⟪Dtilde.kerElem X K H z, D.kerElem X K H x⟫_ℝ) X :=
    (continuous_id.inner continuous_const).comp_continuousOn
      (Dtilde.continuousOn_kerElem hX hK hRep)
  have hcont_rhs : ContinuousOn (fun z ↦ D.applyKernelPair X K Dtilde z x) X := by
    simp only [RKHS.VectorDiffOp.applyKernelPair_def, Finsupp.sum]
    refine continuousOn_finset_sum_helper Finset.univ fun p _ ↦ ?_
    refine continuousOn_finset_sum_helper Finset.univ fun q _ ↦ ?_
    refine ContinuousOn.const_smul ?_ (Dtilde.beta p * D.beta q)
    refine continuousOn_finset_sum_helper (Dtilde.ops p).coeff.support fun rtilde _ ↦ ?_
    refine continuousOn_finset_sum_helper (D.ops q).coeff.support fun r _ ↦ ?_
    refine ContinuousOn.const_smul ?_ ((Dtilde.ops p).coeff rtilde * (D.ops q).coeff r)
    exact (hK.contDiffOn_fst rtilde.1 r.1 rtilde.2 r.2 x hx p q).continuousOn
  exact eqOn_of_eqOn_interior hX hcont_lhs hcont_rhs
    (fun z hz ↦ VectorDiffOp.inner_kerElem_kerElem_interior D Dtilde hX hU hK hRep hz hx) hx'

/-! ### 7. Non-Vacuity Witness on `[0, 1]` -/

example :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (D : RKHS.VectorDiffOp 1 1 1) (hK_psd : RKHS.IsMatrixKernel X K),
      Convex ℝ X ∧ (interior X).Nonempty ∧ RKHS.IsMixedContDiffOn 1 K X ∧
      RKHS.IsMatrixKernelRepresentation X K (RKHS.MatrixVRKHS X K hK_psd) ∧
      (∀ (y : X) (x : X),
        D.apply X (fun z ↦ RKHS.extendByZero X (fun w ↦
          RKHS.kerFun (RKHS.MatrixVRKHS X K hK_psd) y (EuclideanSpace.single 0 1) w) z) x.1 =
          ⟪RKHS.kerFun (RKHS.MatrixVRKHS X K hK_psd) y (EuclideanSpace.single 0 1),
            D.kerElem X K (RKHS.MatrixVRKHS X K hK_psd) x.1⟫_ℝ) ∧
      (∀ (x' x : X),
        ⟪D.kerElem X K (RKHS.MatrixVRKHS X K hK_psd) x'.1,
          D.kerElem X K (RKHS.MatrixVRKHS X K hK_psd) x.1⟫_ℝ = 1) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x y ↦ Matrix.of fun (_ _ : Fin 1) ↦ 1 + x 0 * y 0
  let D : RKHS.VectorDiffOp 1 1 1 :=
    { beta := fun _ ↦ 1
      ops := fun _ ↦ ScalarDiffOp.partial 0 le_rfl }
  have hconv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1, hy.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hy.2]
  have hne : (interior X).Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    refine ⟨x₀, mem_interior.mpr
      ⟨Metric.ball x₀ (1 / 4), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hcoord : |z 0 - x₀ 0| < 1 / 4 := by
      have hle : |z 0 - x₀ 0| ≤ ‖z - x₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x₀) 0
      linarith
    have hx₀_0 : x₀ 0 = 1 / 2 := rfl
    rw [hx₀_0, abs_sub_lt_iff] at hcoord
    exact ⟨by linarith, by linarith⟩
  have hK_psd : IsMatrixKernel X K := by
    refine ⟨fun x y ↦ by ext i j; fin_cases i; fin_cases j; simp [K]; ring, ?_⟩
    intro N x v _
    have hsum :
        (∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin 1, ∑ q : Fin 1,
          v i p * K (x i) (x j) p q * v j q) =
        (∑ i : Fin N, v i 0) ^ 2 + (∑ i : Fin N, v i 0 * x i 0) ^ 2 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        K, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    positivity
  have hK : IsMixedContDiffOn 1 K X := by
    refine isMixedContDiffOn_of_entries 1 (fun i j ↦ ?_) (uniqueDiffOn_convex hconv hne)
    fin_cases i; fin_cases j
    have h1 : ContDiff ℝ (2 * 1 : ℕ)
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 : ℝ) + (coordProj 1 0 p.1) * (coordProj 1 0 p.2)) :=
      contDiff_const.add
        (((coordProj 1 0).contDiff.comp contDiff_fst).mul
          ((coordProj 1 0).contDiff.comp contDiff_snd))
    simpa [K, coordProj_apply] using h1.contDiffOn (s := X ×ˢ X)
  let H := MatrixVRKHS X K hK_psd
  have hRep : IsMatrixKernelRepresentation X K H :=
    isMatrixKernelRepresentation_ofKernel X K hK_psd
  have hX : X ⊆ closure (interior X) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hU : UniqueDiffOn ℝ X := uniqueDiffOn_convex hconv hne
  refine ⟨X, K, D, hK_psd, hconv, hne, hK, hRep, ?_, ?_⟩
  · intro y x
    exact VectorDiffOp.inner_kerElem_eq_of_convex D hconv hne hK hRep
      (RKHS.kerFun H y (EuclideanSpace.single 0 1)) x.2
  · intro x' x
    have hD_beta : D.beta 0 = 1 := rfl
    have hD_op : D.ops 0 = ScalarDiffOp.monomial (Pi.single 0 1) (by decide) 1 := rfl
    rw [VectorDiffOp.inner_kerElem_kerElem D D hX hU hK hRep x'.2 x.2,
      D.applyKernelPair_eq_apply_applyKernelLeft hK hU D x'.2 x.2,
      RKHS.VectorDiffOp.apply_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hD_beta, hD_op, ScalarDiffOp.apply_monomial, RKHS.VectorDiffOp.applyKernelLeft_apply, one_mul,
      multiPartialDerivWithin_single]
    have hK_eq : ∀ a b : EuclideanSpace ℝ (Fin 1), K a b 0 0 = 1 + a 0 * b 0 := fun _ _ ↦ rfl
    have heq_w : EqOn (fun z ↦ partialDerivWithin X 0 (fun w ↦ K z w 0 0) x.1)
        (fun z ↦ z 0) X := by
      intro z _
      dsimp only
      have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ K z w 0 0)
          (z 0 • coordProj 1 0) x.1 := by
        simpa only [hK_eq, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, coordProj_apply] using
          ((coordProj 1 0).hasFDerivAt.const_smul (z 0)).const_add (1 : ℝ)
      rw [partialDerivWithin_def, hfd.hasFDerivWithinAt.fderivWithin (hU x.1 x.2)]
      simp [coordProj_apply]
    rw [partialDerivWithin_congr heq_w x'.2 0]
    have hfd_outer : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (coordProj 1 0) x'.1 :=
      (coordProj 1 0).hasFDerivAt
    rw [partialDerivWithin_def, hfd_outer.hasFDerivWithinAt.fderivWithin (hU x'.1 x'.2)]
    simp [coordProj_apply]

end HigherOrderBoundary

end PaperLib.InnerProductSpace
