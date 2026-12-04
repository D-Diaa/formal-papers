module

public import PaperLib.Analysis.InnerProductSpace.KernelMeanEmbedding.TranslationInvariant
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Gaussian.Measure
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian and Laplacian Reproducing Kernel Hilbert Spaces

Concrete $c_0$-universal, $C_0$-universal, characteristic, infinite-dimensional, and arbitrary-
subset restriction suites (`RKHS.RestrictSpace`) for the three standard multivariate radial /
translation-invariant kernels:

1. **Multivariate Gaussian RKHS (`PaperLib.RKHS.GaussianMultivarRKHS`):**
   $k_{\mathrm{Gauss}, a}(x, y) = \exp(-a\|x - y\|_2^2)$ on `EuclideanSpace ℝ (Fin d)` (`0 < a`).
2. **Multivariate $\ell^1$-Laplacian RKHS (`PaperLib.RKHS.LaplacianL1RKHS`):**
   $k_{\ell^1, a}(x, y) = \exp(-a\sum_i |x_i - y_i|)$ on `EuclideanSpace ℝ (Fin d)` (`0 < a`), via
   the product Cauchy Bochner spectral measure.
3. **Multivariate $\ell^2$-Laplacian RKHS (`PaperLib.RKHS.LaplacianL2RKHS`):**
   $k_{\ell^2, a}(x, y) = \exp(-a\|x - y\|)$ on any finite-dimensional real inner-product space
   `V` (`0 < a`), via the Bernstein–Gaussian subordinated Bochner spectral measure.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. J. Smola, *A kernel two-sample
  test*, Journal of Machine Learning Research (2012), https://doi.org/10.5555/2188385.2188410.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, https://doi.org/10.1017/cbo9781316219232.
* B. K. Sriperumbudur, K. Fukumizu, and G. R. G. Lanckriet, *Universality, Characteristic Kernels
  and RKHS Embedding of Measures*, Journal of Machine Learning Research (2011),
  https://doi.org/10.5555/1953048.2021077.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Submodule
  TopologicalSpace
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace NNReal Topology ZeroAtInfty

namespace PaperLib.RKHS

open _root_.RKHS
open _root_.MeasureTheory.SignedMeasure
open PaperLib.MeasureTheory.SignedMeasure

private lemma posSemidef_real_of_ofReal.{u_W} {W : Type u_W} [AddCommGroup W] {ψ : W → ℝ}
    (hpd : Matrix.PosSemidef fun a b : W ↦ (ψ (a - b) : ℂ)) :
    Matrix.PosSemidef fun x y : W ↦ ψ (x - y) := by
  refine (TauCeti.posSemidef_iff_finite_sum.{0, u_W, 0} (R := ℝ)).mpr ⟨fun a b ↦ ?_, ?_⟩
  · simpa only [Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_re,
      star_trivial] using congrArg Complex.re (hpd.isHermitian.apply b a)
  · intro ι _ v x
    have h := ((TauCeti.posSemidef_iff_finite_sum.{0, u_W, 0} (R := ℂ)).mp hpd).2
      v (fun i ↦ ↑(x i))
    have heq : (∑ i, ∑ j, star (x i : ℂ) * (ψ (v i - v j) : ℂ) * (x j : ℂ)) =
        ((∑ i, ∑ j, star (x i) * ψ (v i - v j) * x j : ℝ) : ℂ) := by
      push_cast; simp only [RCLike.star_def, Complex.conj_ofReal, star_trivial]
    rwa [heq, Complex.zero_le_real] at h

private lemma posSemidef_scalarIdCLM {E : Type*} {k : E → E → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : E ↦ k x y • ContinuousLinearMap.id ℝ ℝ).PosSemidef := by
  have hsymm (a b : E) : k a b = k b a := by
    simpa only [star_trivial] using hk.isHermitian.apply b a
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel']; refine ⟨funext₂ fun x y ↦ ?_, fun vv ↦ ?_⟩
  · rw [Matrix.conjTranspose_apply, star_eq_adjoint, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint_id, conj_trivial, hsymm]
  · have heq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪(k x' x • ContinuousLinearMap.id ℝ ℝ) w, w'⟫_ℝ) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ w * k x x' * w' :=
      Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
          conj_trivial, hsymm x' x]; ring
    change 0 ≤ vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪(k x' x • ContinuousLinearMap.id ℝ ℝ) w, w'⟫_ℝ
    rw [heq]; exact hk.2 vv

private lemma posSemidef_of_bochnerRep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (Λ : Measure V)
    (ψ : V → ℝ) (hrep : ∀ z : V, (ψ z : ℂ) = ∫ q, TauCeti.fourierAtom z q ∂Λ) :
    Matrix.PosSemidef fun x y : V ↦ ψ (x - y) :=
  posSemidef_real_of_ofReal <| TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp
    (TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq Λ
      (F := fun z ↦ (ψ z : ℂ)) hrep).2

private lemma tendsto_exp_neg_mul_norm_cocompact {V : Type*} [NormedAddCommGroup V]
    [ProperSpace V] {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : V ↦ Real.exp (-(a * ‖z‖))) (cocompact V) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
    (tendsto_norm_cocompact_atTop (E := V)).const_mul_atTop ha

private lemma tendsto_exp_neg_mul_norm_sq_cocompact {V : Type*} [NormedAddCommGroup V]
    [ProperSpace V] {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : V ↦ Real.exp (-(a * ‖z‖ ^ 2))) (cocompact V) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := V))).const_mul_atTop ha

private lemma infinite_euclideanSpace (d : ℕ) [NeZero d] :
    Infinite (EuclideanSpace ℝ (Fin d)) :=
  Infinite.of_surjective
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
    fun r ↦ ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ r), rfl⟩

private lemma infinite_of_nontrivial_normedSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] : Infinite V :=
  let ⟨_, hv⟩ := exists_ne (0 : V)
  Infinite.of_injective (fun t : ℝ ↦ t • _) fun _ _ h ↦ smul_left_injective ℝ hv h

private lemma continuous_scalarFeatureMap_of_eq {ℋ V : Type*} [TopologicalSpace V]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ V ℝ]
    {k : V → V → ℝ} (hker : scalarKernel ℋ = k) (hc : Continuous (Function.uncurry k)) :
    Continuous (scalarFeatureMap ℋ) :=
  (continuous_scalarFeatureMap_iff_continuous_scalarKernel.mpr (hker ▸ hc))

private lemma separableSpace_of_continuous_scalarFeatureMap {ℋ V : Type*} [TopologicalSpace V]
    [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ V ℝ] (hc : Continuous (scalarFeatureMap ℋ)) :
    TopologicalSpace.SeparableSpace ℋ :=
  separableSpace_of_continuous_scalarKernel
    (continuous_scalarFeatureMap_iff_continuous_scalarKernel.mp hc)

/-! ### 1. Multivariate Gaussian RKHS on `EuclideanSpace ℝ (Fin d)` -/

section GaussianMultivar

/-- Multivariate Gaussian kernel $k_{\mathrm{Gauss}, a}(x, y) \coloneqq \exp(-a\|x - y\|^2)$. -/
noncomputable def gaussianMultivarKernelFun (d : ℕ) (a : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-(a * ‖x - y‖ ^ 2))

/-- Definitional formula for `PaperLib.RKHS.gaussianMultivarKernelFun`. -/
theorem gaussianMultivarKernelFun_def (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianMultivarKernelFun d a x y = Real.exp (-(a * ‖x - y‖ ^ 2)) := by rfl

@[simp]
theorem gaussianMultivarKernelFun_self (d : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMultivarKernelFun d a x x = 1 := by simp [gaussianMultivarKernelFun]

/-- Strict positivity $k_{\mathrm{Gauss}, a}(x, y) > 0$. -/
theorem gaussianMultivarKernelFun_pos (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianMultivarKernelFun d a x y := Real.exp_pos _

/-- Symmetry $k_{\mathrm{Gauss}, a}(x, y) = k_{\mathrm{Gauss}, a}(y, x)$. -/
theorem gaussianMultivarKernelFun_comm (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianMultivarKernelFun d a x y = gaussianMultivarKernelFun d a y x := by
  simp [gaussianMultivarKernelFun, norm_sub_rev]

/-- The multivariate Gaussian kernel on $\mathbb{R}^d$ is positive semidefinite for `0 < a`. -/
theorem posSemidef_gaussianMultivarKernelFun {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Matrix.PosSemidef (gaussianMultivarKernelFun d a) :=
  posSemidef_of_bochnerRep ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
    ((Real.sqrt (2 * a) / (2 * Real.pi)) • ·))
    (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(a * ‖z‖ ^ 2))) fun z ↦ by
      simpa only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
        using (TauCeti.integral_fourierAtom_map_smul_stdGaussian ha.le z).symm

/-- The Bochner spectral measure of the multivariate Gaussian kernel has full support. -/
theorem support_bochnerMeasure_gaussianMultivar {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (TauCeti.bochnerMeasure
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-(a * ‖z‖ ^ 2)) : ℂ))).support =
        Set.univ := by
  let e := Homeomorph.smulOfNeZero (Real.sqrt (2 * a) / (2 * Real.pi))
    (div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)) (α := EuclideanSpace ℝ (Fin d))
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-(a * ‖z‖ ^ 2)) : ℂ)) =
      fun z ↦ Complex.exp (-(a * ‖z‖ ^ 2 : ℝ)) from funext fun z ↦ by push_cast; rfl,
    ← TauCeti.map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_mul_sq_norm
      (V := EuclideanSpace ℝ (Fin d)) ha.le,
    show ((Real.sqrt (2 * a) / (2 * Real.pi)) • · :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = e from
      funext fun x ↦ by simp [e]]
  rw [MeasureTheory.Measure.support_map_homeomorph,
    TauCeti.Probability.support_stdGaussian (EuclideanSpace ℝ (Fin d)),
    Set.image_univ_of_surjective e.surjective]

/-- The multivariate Gaussian kernel on $\mathbb{R}^d$ is $c_0$-universal. -/
theorem isC0UniversalKernel_gaussianMultivarKernelFun {d : ℕ} {a : ℝ} (ha : 0 < a) :
    IsC0UniversalKernel (gaussianMultivarKernelFun d a) :=
  isC0UniversalKernel_translationInvariant_of_support_eq_univ (by fun_prop)
    (posSemidef_gaussianMultivarKernelFun ha) (support_bochnerMeasure_gaussianMultivar ha)

/-- Operator-valued multivariate Gaussian kernel matrix on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMultivarKernelMatrix (d : ℕ) {a : ℝ} (_ : 0 < a) :
    Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ gaussianMultivarKernelFun d a x y • ContinuousLinearMap.id ℝ ℝ

/-- Definitional formula for `PaperLib.RKHS.gaussianMultivarKernelMatrix`. -/
theorem gaussianMultivarKernelMatrix_def (d : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussianMultivarKernelMatrix d ha = Matrix.of fun x y ↦
      gaussianMultivarKernelFun d a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

@[simp]
theorem gaussianMultivarKernelMatrix_apply (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin d)) : gaussianMultivarKernelMatrix d ha x y =
      gaussianMultivarKernelFun d a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- `PaperLib.RKHS.gaussianMultivarKernelMatrix d ha` is positive semidefinite. -/
theorem posSemidef_gaussianMultivarKernelMatrix (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (gaussianMultivarKernelMatrix d ha).PosSemidef :=
  posSemidef_scalarIdCLM (posSemidef_gaussianMultivarKernelFun ha)

/-- The **multivariate Gaussian RKHS** on `EuclideanSpace ℝ (Fin d)` for width `0 < a`. -/
@[expose] noncomputable def GaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) : Type :=
  @_root_.RKHS.OfKernel ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
    (gaussianMultivarKernelMatrix d ha) ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩

noncomputable instance instNormedAddCommGroupGaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    NormedAddCommGroup (GaussianMultivarRKHS d ha) := by
  let _ : Fact (gaussianMultivarKernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩
  exact inferInstanceAs
    (NormedAddCommGroup (_root_.RKHS.OfKernel (gaussianMultivarKernelMatrix d ha)))

noncomputable instance instInnerProductSpaceGaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    InnerProductSpace ℝ (GaussianMultivarRKHS d ha) := by
  let _ : Fact (gaussianMultivarKernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩
  exact inferInstanceAs
    (InnerProductSpace ℝ (_root_.RKHS.OfKernel (gaussianMultivarKernelMatrix d ha)))

noncomputable instance instCompleteSpaceGaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    CompleteSpace (GaussianMultivarRKHS d ha) := by
  let _ : Fact (gaussianMultivarKernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩
  exact inferInstanceAs
    (CompleteSpace (_root_.RKHS.OfKernel (gaussianMultivarKernelMatrix d ha)))

noncomputable instance instRKHSGaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    _root_.RKHS ℝ (GaussianMultivarRKHS d ha) (EuclideanSpace ℝ (Fin d)) ℝ := by
  let _ : Fact (gaussianMultivarKernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩
  exact inferInstanceAs
    (_root_.RKHS ℝ (_root_.RKHS.OfKernel (gaussianMultivarKernelMatrix d ha))
      (EuclideanSpace ℝ (Fin d)) ℝ)

private lemma kernel_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    _root_.RKHS.kernel (GaussianMultivarRKHS d ha) = gaussianMultivarKernelMatrix d ha := by
  let _ : Fact (gaussianMultivarKernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_gaussianMultivarKernelMatrix d ha⟩
  change _root_.RKHS.kernel (𝕜 := ℝ)
      (_root_.RKHS.OfKernel (gaussianMultivarKernelMatrix d ha)) =
    gaussianMultivarKernelMatrix d ha
  exact _root_.RKHS.OfKernel.kernel_ofKernel

/-- Scalar kernel of `PaperLib.RKHS.GaussianMultivarRKHS d ha`. -/
theorem scalarKernel_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    scalarKernel (GaussianMultivarRKHS d ha) = gaussianMultivarKernelFun d a := by
  ext x y
  rw [_root_.RKHS.scalarKernel_def, kernel_gaussianMultivarRKHS,
    gaussianMultivarKernelMatrix_apply]
  simp

/-- Pointwise evaluation of `RKHS.scalarKernel (PaperLib.RKHS.GaussianMultivarRKHS d ha)`. -/
theorem scalarKernel_gaussianMultivarRKHS_apply (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin d)) :
    scalarKernel (GaussianMultivarRKHS d ha) x y = gaussianMultivarKernelFun d a x y :=
  congr_fun₂ (scalarKernel_gaussianMultivarRKHS d ha) x y

/-- Every feature vector of `PaperLib.RKHS.GaussianMultivarRKHS d ha` has unit norm. -/
theorem norm_scalarFeatureMap_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) : ‖scalarFeatureMap (GaussianMultivarRKHS d ha) x‖ = 1 := by
  rw [norm_scalarFeatureMap, scalarKernel_gaussianMultivarRKHS_apply]; simp

/-- The canonical feature map of `PaperLib.RKHS.GaussianMultivarRKHS d ha` is continuous. -/
theorem continuous_scalarFeatureMap_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (scalarFeatureMap (GaussianMultivarRKHS d ha)) :=
  continuous_scalarFeatureMap_of_eq (scalarKernel_gaussianMultivarRKHS d ha) (by
    change Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(a * ‖p.1 - p.2‖ ^ 2)); fun_prop)

/-- Typeclass witness that `PaperLib.RKHS.GaussianMultivarRKHS d ha` is separable. -/
instance instSeparableSpaceGaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    TopologicalSpace.SeparableSpace (GaussianMultivarRKHS d ha) :=
  separableSpace_of_continuous_scalarFeatureMap
    (continuous_scalarFeatureMap_gaussianMultivarRKHS d ha)

/-- `PaperLib.RKHS.GaussianMultivarRKHS d ha` is a $C_0(\mathbb{R}^d)$-kernel RKHS. -/
theorem isC0Kernel_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsC0Kernel (GaussianMultivarRKHS d ha) :=
  isC0Kernel_of_translationInvariant (scalarKernel_gaussianMultivarRKHS_apply d ha)
    (by fun_prop) (tendsto_exp_neg_mul_norm_sq_cocompact ha)

/-- `PaperLib.RKHS.GaussianMultivarRKHS d ha` is $C_0(\mathbb{R}^d)$-universal. -/
theorem isC0Universal_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsC0Universal (GaussianMultivarRKHS d ha) :=
  isC0Universal_of_translationInvariant_support_eq_univ
    (scalarKernel_gaussianMultivarRKHS_apply d ha) (by fun_prop)
    (tendsto_exp_neg_mul_norm_sq_cocompact ha) (support_bochnerMeasure_gaussianMultivar ha)

/-- Universal $L^2(\rho)$-density of `PaperLib.RKHS.GaussianMultivarRKHS d ha`. -/
theorem denseRange_toL2CLM_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel
      (isC0Kernel_gaussianMultivarRKHS d ha) ρ)) :=
  (isC0Universal_gaussianMultivarRKHS d ha).denseRange_toL2CLM ρ

/-- `PaperLib.RKHS.GaussianMultivarRKHS d ha` is characteristic on $\mathbb{R}^d$. -/
theorem isCharacteristic_gaussianMultivarRKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsCharacteristic (GaussianMultivarRKHS d ha) :=
  (isC0Universal_gaussianMultivarRKHS d ha).isCharacteristic

/-- For `d ≥ 1`, `PaperLib.RKHS.GaussianMultivarRKHS d ha` is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_gaussianMultivarRKHS (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    ¬ FiniteDimensional ℝ (GaussianMultivarRKHS d ha) :=
  have := infinite_euclideanSpace d
  not_finiteDimensional_of_isC0Universal (isC0Universal_gaussianMultivarRKHS d ha)

/-- Universal $L^2(\rho)$-density on arbitrary subsets $E \subseteq \mathbb{R}^d$. -/
theorem denseRange_toL2CLM_gaussianMultivarRKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_restrictSpace_of_bdd_diag
      (stronglyMeasurable_scalarFeatureMap_restrictSpace
        (continuous_scalarFeatureMap_gaussianMultivarRKHS d ha) E) (C := 1)
      (fun _ ↦ by rw [scalarKernel_gaussianMultivarRKHS_apply, gaussianMultivarKernelFun_self])
      ρ)) :=
  denseRange_toL2CLM_restrictSpace_of_isC0Universal (isC0Universal_gaussianMultivarRKHS d ha) E _

/-- Characteristicness on arbitrary subsets $E \subseteq \mathbb{R}^d$. -/
theorem isCharacteristic_gaussianMultivarRKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E] :
    IsCharacteristic (RestrictSpace (GaussianMultivarRKHS d ha) E) :=
  isCharacteristic_restrictSpace (isCharacteristic_gaussianMultivarRKHS d ha)
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel (isC0Kernel_gaussianMultivarRKHS d ha)) E

/-- Infinite-dimensionality on arbitrary infinite subsets $E \subseteq \mathbb{R}^d$. -/
theorem not_finiteDimensional_gaussianMultivarRKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E] [Infinite E] :
    ¬ FiniteDimensional ℝ (RestrictSpace (GaussianMultivarRKHS d ha) E) :=
  not_finiteDimensional_restrictSpace_of_isC0Universal (isC0Universal_gaussianMultivarRKHS d ha) E

/-- Closed-subset restriction preserves $C_0(E)$-kernel membership. -/
theorem isC0Kernel_gaussianMultivarRKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E) :
    IsC0Kernel (RestrictSpace (GaussianMultivarRKHS d ha) E) :=
  isC0Kernel_restrictSpace hE (isC0Kernel_gaussianMultivarRKHS d ha)

/-- Closed-subset restriction preserves $C_0(E)$-universality. -/
theorem isC0Universal_gaussianMultivarRKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    {E : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace E] [BorelSpace E] (hE : IsClosed E) :
    IsC0Universal (RestrictSpace (GaussianMultivarRKHS d ha) E) :=
  isC0Universal_restrictSpace hE (isC0Universal_gaussianMultivarRKHS d ha)

end GaussianMultivar

/-! ### 2. Multivariate $\ell^1$-Laplacian RKHS on `EuclideanSpace ℝ (Fin d)` -/

section LaplacianL1

/-- Multivariate $\ell^1$-Laplacian kernel
$k_{\ell^1, a}(x, y) \coloneqq \exp(-a \sum_i |x_i - y_i|)$. -/
noncomputable def laplacianL1KernelFun (d : ℕ) (a : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-(a * ∑ i : Fin d, |x i - y i|))

/-- Definitional formula for `PaperLib.RKHS.laplacianL1KernelFun`. -/
theorem laplacianL1KernelFun_def (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplacianL1KernelFun d a x y = Real.exp (-(a * ∑ i : Fin d, |x i - y i|)) := by rfl

@[simp]
theorem laplacianL1KernelFun_self (d : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianL1KernelFun d a x x = 1 := by simp [laplacianL1KernelFun]

/-- Strict positivity $k_{\ell^1, a}(x, y) > 0$. -/
theorem laplacianL1KernelFun_pos (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < laplacianL1KernelFun d a x y := Real.exp_pos _

/-- Symmetry $k_{\ell^1, a}(x, y) = k_{\ell^1, a}(y, x)$. -/
theorem laplacianL1KernelFun_comm (d : ℕ) (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplacianL1KernelFun d a x y = laplacianL1KernelFun d a y x := by
  simp only [laplacianL1KernelFun, abs_sub_comm]

private noncomputable def cauchyDensity1D (a ξ : ℝ) : ℝ := 2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)

private lemma continuous_cauchyDensity1D {a : ℝ} (ha : 0 < a) : Continuous (cauchyDensity1D a) :=
  continuous_const.div (continuous_const.add (by fun_prop)) fun _ ↦ by positivity

private lemma integrable_cauchyDensity1D {a : ℝ} (ha : 0 < a) :
    Integrable (cauchyDensity1D a) := by
  rw [show cauchyDensity1D a = fun ξ ↦ (2 / a) * (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹ from
    funext fun ξ ↦ by dsimp only [cauchyDensity1D]; field_simp [ha.ne']]
  exact (integrable_inv_one_add_mul_sq
    (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha.ne')).const_mul _

private noncomputable def cauchyMeasure1D (a : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ : ℝ ↦ ENNReal.ofReal (cauchyDensity1D a ξ)

private lemma integral_fourierAtom_cauchyMeasure1D {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∫ ξ : ℝ, TauCeti.fourierAtom z ξ ∂(cauchyMeasure1D a) = (Real.exp (-(a * |z|)) : ℂ) := by
  have hf_c : Continuous fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hft : 𝓕 (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) =
      fun ξ : ℝ ↦ (cauchyDensity1D a ξ : ℂ) := funext (TauCeti.fourier_exp_neg_mul_abs ha)
  have hinv := congrFun (hf_c.fourierInv_fourier_eq
    (Complex.ofRealCLM.integrable_comp (TauCeti.integrable_exp_neg_mul_abs ha))
    (hft ▸ Complex.ofRealCLM.integrable_comp (integrable_cauchyDensity1D ha))) (-z)
  rw [hft, Real.fourierInv_eq_fourier_neg, neg_neg, abs_neg] at hinv
  rw [cauchyMeasure1D, integral_withDensity_eq_integral_toReal_smul₀
    (continuous_cauchyDensity1D ha).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun ξ : ℝ ↦ (ENNReal.ofReal (cauchyDensity1D a ξ)).toReal • TauCeti.fourierAtom z ξ) =
      fun ξ ↦ TauCeti.fourierAtom z ξ * (cauchyDensity1D a ξ : ℂ) from funext fun ξ ↦ by
        rw [ENNReal.toReal_ofReal (by dsimp [cauchyDensity1D]; positivity),
          Complex.real_smul, mul_comm],
    ← TauCeti.fourier_eq_integral_fourierAtom_mul, hinv]

private lemma isProbabilityMeasure_cauchyMeasure1D {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (cauchyMeasure1D a) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_cauchyDensity1D ha).2
  refine isProbabilityMeasure_iff_real.mpr ?_
  have h0 := integral_fourierAtom_cauchyMeasure1D ha 0
  simp only [TauCeti.fourierAtom_zero_left, integral_const, Complex.real_smul, mul_one,
    abs_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one] at h0
  simpa using congrArg Complex.re h0

private noncomputable def cauchyProductMeasure (d : ℕ) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ cauchyMeasure1D a).map (EuclideanSpace.equiv (Fin d) ℝ).symm

private lemma integral_fourierAtom_cauchyProductMeasure {d : ℕ} {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ q, TauCeti.fourierAtom z q ∂(cauchyProductMeasure d a) =
      (Real.exp (-(a * ∑ i : Fin d, |z i|)) : ℂ) := by
  have := isProbabilityMeasure_cauchyMeasure1D ha
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  rw [cauchyProductMeasure, integral_map e.continuous.measurable.aemeasurable
    (TauCeti.continuous_fourierAtom z).aestronglyMeasurable,
    show (fun ξ : Fin d → ℝ ↦ TauCeti.fourierAtom z (e ξ)) =
      fun ξ ↦ ∏ i : Fin d, TauCeti.fourierAtom (z i) (ξ i) from funext fun ξ ↦ by
        have hinner : ⟪e ξ, z⟫_ℝ = ∑ i : Fin d, z i * ξ i := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp [e, RCLike.inner_apply, conj_trivial, mul_comm]
        simp only [TauCeti.fourierAtom_apply, hinner, RCLike.inner_apply, conj_trivial,
          ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum],
    integral_fintype_prod_eq_prod (fun i : Fin d ↦ fun r : ℝ ↦ TauCeti.fourierAtom (z i) r)]
  simp only [integral_fourierAtom_cauchyMeasure1D ha, ← Complex.ofReal_prod, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- The multivariate $\ell^1$-Laplacian kernel on $\mathbb{R}^d$ is positive semidefinite. -/
theorem posSemidef_laplacianL1KernelFun {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Matrix.PosSemidef (laplacianL1KernelFun d a) := by
  have := isProbabilityMeasure_cauchyMeasure1D ha
  have : IsFiniteMeasure (cauchyProductMeasure d a) := Measure.isFiniteMeasure_map _ _
  change Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦
    Real.exp (-(a * ∑ i : Fin d, |x i - y i|))
  simpa only [PiLp.sub_apply] using posSemidef_of_bochnerRep (cauchyProductMeasure d a)
    (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(a * ∑ i : Fin d, |z i|)))
    fun z ↦ (integral_fourierAtom_cauchyProductMeasure ha z).symm

/-- Bochner spectral measure of the multivariate $\ell^1$-Laplacian kernel has full support. -/
theorem support_bochnerMeasure_laplacianL1 {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (TauCeti.bochnerMeasure (fun z : EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (-(a * ∑ i : Fin d, |z i|)) : ℂ))).support = Set.univ := by
  have := isProbabilityMeasure_cauchyMeasure1D ha
  have : IsFiniteMeasure (cauchyProductMeasure d a) := Measure.isFiniteMeasure_map _ _
  rw [(TauCeti.eq_bochnerMeasure (cauchyProductMeasure d a)
    fun z ↦ (integral_fourierAtom_cauchyProductMeasure ha z).symm).symm, cauchyProductMeasure]
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  have h1D : (cauchyMeasure1D a).support = Set.univ := by
    have hpos : ∀ ξ : ℝ, 0 < cauchyDensity1D a ξ := fun ξ ↦ by dsimp [cauchyDensity1D]; positivity
    rw [cauchyMeasure1D, MeasureTheory.Measure.support_withDensity_ofReal
      (continuous_cauchyDensity1D ha) (fun ξ ↦ (hpos ξ).le), tsupport,
      show Function.support (cauchyDensity1D a) = Set.univ from by ext ξ; simp [(hpos ξ).ne'],
      closure_univ]
  change ((Measure.pi fun _ : Fin d ↦ cauchyMeasure1D a).map e).support = Set.univ
  rw [MeasureTheory.Measure.support_map_homeomorph, MeasureTheory.Measure.support_pi, h1D,
    show Set.univ.pi (fun _ : Fin d ↦ (Set.univ : Set ℝ)) = Set.univ from by ext x; simp,
    Set.image_univ_of_surjective e.surjective]

/-- The multivariate $\ell^1$-Laplacian kernel on $\mathbb{R}^d$ is $c_0$-universal. -/
theorem isC0UniversalKernel_laplacianL1KernelFun {d : ℕ} {a : ℝ} (ha : 0 < a) :
    IsC0UniversalKernel (laplacianL1KernelFun d a) :=
  isC0UniversalKernel_translationInvariant_of_support_eq_univ (by fun_prop)
    (posSemidef_laplacianL1KernelFun ha) (support_bochnerMeasure_laplacianL1 ha)

private lemma tendsto_laplacianL1_cocompact {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(a * ∑ i : Fin d, |z i|)))
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_mul_norm_cocompact (V := EuclideanSpace ℝ (Fin d)) ha)
    (fun z ↦ (Real.exp_pos _).le) fun z ↦ Real.exp_le_exp.mpr <| neg_le_neg <|
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg z)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_) ha.le
  rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg (z i)) (abs_nonneg (z j)))
    (Finset.mem_univ i)

/-- Operator-valued $\ell^1$-Laplacian kernel matrix on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def laplacianL1KernelMatrix (d : ℕ) {a : ℝ} (_ : 0 < a) :
    Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ laplacianL1KernelFun d a x y • ContinuousLinearMap.id ℝ ℝ

/-- Definitional formula for `PaperLib.RKHS.laplacianL1KernelMatrix`. -/
theorem laplacianL1KernelMatrix_def (d : ℕ) {a : ℝ} (ha : 0 < a) :
    laplacianL1KernelMatrix d ha = Matrix.of fun x y ↦
      laplacianL1KernelFun d a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

@[simp]
theorem laplacianL1KernelMatrix_apply (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin d)) : laplacianL1KernelMatrix d ha x y =
      laplacianL1KernelFun d a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- `PaperLib.RKHS.laplacianL1KernelMatrix d ha` is positive semidefinite. -/
theorem posSemidef_laplacianL1KernelMatrix (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (laplacianL1KernelMatrix d ha).PosSemidef :=
  posSemidef_scalarIdCLM (posSemidef_laplacianL1KernelFun ha)

/-- The **multivariate $\ell^1$-Laplacian RKHS** on `EuclideanSpace ℝ (Fin d)` for `0 < a`. -/
@[expose] noncomputable def LaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) : Type :=
  @_root_.RKHS.OfKernel ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
    (laplacianL1KernelMatrix d ha) ⟨posSemidef_laplacianL1KernelMatrix d ha⟩

noncomputable instance instNormedAddCommGroupLaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    NormedAddCommGroup (LaplacianL1RKHS d ha) := by
  let _ : Fact (laplacianL1KernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_laplacianL1KernelMatrix d ha⟩
  exact inferInstanceAs
    (NormedAddCommGroup (_root_.RKHS.OfKernel (laplacianL1KernelMatrix d ha)))

noncomputable instance instInnerProductSpaceLaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    InnerProductSpace ℝ (LaplacianL1RKHS d ha) := by
  let _ : Fact (laplacianL1KernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_laplacianL1KernelMatrix d ha⟩
  exact inferInstanceAs
    (InnerProductSpace ℝ (_root_.RKHS.OfKernel (laplacianL1KernelMatrix d ha)))

noncomputable instance instCompleteSpaceLaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    CompleteSpace (LaplacianL1RKHS d ha) := by
  let _ : Fact (laplacianL1KernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_laplacianL1KernelMatrix d ha⟩
  exact inferInstanceAs
    (CompleteSpace (_root_.RKHS.OfKernel (laplacianL1KernelMatrix d ha)))

noncomputable instance instRKHSLaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    _root_.RKHS ℝ (LaplacianL1RKHS d ha) (EuclideanSpace ℝ (Fin d)) ℝ := by
  let _ : Fact (laplacianL1KernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_laplacianL1KernelMatrix d ha⟩
  exact inferInstanceAs
    (_root_.RKHS ℝ (_root_.RKHS.OfKernel (laplacianL1KernelMatrix d ha))
      (EuclideanSpace ℝ (Fin d)) ℝ)

private lemma kernel_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    _root_.RKHS.kernel (LaplacianL1RKHS d ha) = laplacianL1KernelMatrix d ha := by
  let _ : Fact (laplacianL1KernelMatrix d ha).PosSemidef :=
    ⟨posSemidef_laplacianL1KernelMatrix d ha⟩
  change _root_.RKHS.kernel (𝕜 := ℝ)
      (_root_.RKHS.OfKernel (laplacianL1KernelMatrix d ha)) =
    laplacianL1KernelMatrix d ha
  exact _root_.RKHS.OfKernel.kernel_ofKernel

/-- Scalar kernel of `PaperLib.RKHS.LaplacianL1RKHS d ha`. -/
theorem scalarKernel_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    scalarKernel (LaplacianL1RKHS d ha) = laplacianL1KernelFun d a := by
  ext x y
  rw [_root_.RKHS.scalarKernel_def, kernel_laplacianL1RKHS,
    laplacianL1KernelMatrix_apply]
  simp

/-- Pointwise evaluation of `RKHS.scalarKernel (PaperLib.RKHS.LaplacianL1RKHS d ha)`. -/
theorem scalarKernel_laplacianL1RKHS_apply (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin d)) :
    scalarKernel (LaplacianL1RKHS d ha) x y = laplacianL1KernelFun d a x y :=
  congr_fun₂ (scalarKernel_laplacianL1RKHS d ha) x y

/-- Every feature vector of `PaperLib.RKHS.LaplacianL1RKHS d ha` has unit norm. -/
theorem norm_scalarFeatureMap_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) : ‖scalarFeatureMap (LaplacianL1RKHS d ha) x‖ = 1 := by
  rw [norm_scalarFeatureMap, scalarKernel_laplacianL1RKHS_apply,
    laplacianL1KernelFun_self, Real.sqrt_one]

/-- The canonical feature map of `PaperLib.RKHS.LaplacianL1RKHS d ha` is continuous. -/
theorem continuous_scalarFeatureMap_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (scalarFeatureMap (LaplacianL1RKHS d ha)) :=
  continuous_scalarFeatureMap_of_eq (scalarKernel_laplacianL1RKHS d ha) (by
    change Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(a * ∑ i : Fin d, |p.1 i - p.2 i|)); fun_prop)

/-- Typeclass witness that `PaperLib.RKHS.LaplacianL1RKHS d ha` is separable. -/
instance instSeparableSpaceLaplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    TopologicalSpace.SeparableSpace (LaplacianL1RKHS d ha) :=
  separableSpace_of_continuous_scalarFeatureMap
    (continuous_scalarFeatureMap_laplacianL1RKHS d ha)

/-- `PaperLib.RKHS.LaplacianL1RKHS d ha` is a $C_0(\mathbb{R}^d)$-kernel RKHS. -/
theorem isC0Kernel_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsC0Kernel (LaplacianL1RKHS d ha) :=
  isC0Kernel_of_translationInvariant
    (fun x y ↦ by rw [scalarKernel_laplacianL1RKHS_apply, laplacianL1KernelFun_def]; simp)
    (by fun_prop) (tendsto_laplacianL1_cocompact ha)

/-- `PaperLib.RKHS.LaplacianL1RKHS d ha` is $C_0(\mathbb{R}^d)$-universal. -/
theorem isC0Universal_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsC0Universal (LaplacianL1RKHS d ha) :=
  isC0Universal_of_translationInvariant_support_eq_univ
    (fun x y ↦ by rw [scalarKernel_laplacianL1RKHS_apply, laplacianL1KernelFun_def]; simp)
    (by fun_prop) (tendsto_laplacianL1_cocompact ha) (support_bochnerMeasure_laplacianL1 ha)

/-- Universal $L^2(\rho)$-density of `PaperLib.RKHS.LaplacianL1RKHS d ha`. -/
theorem denseRange_toL2CLM_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel
      (isC0Kernel_laplacianL1RKHS d ha) ρ)) :=
  (isC0Universal_laplacianL1RKHS d ha).denseRange_toL2CLM ρ

/-- `PaperLib.RKHS.LaplacianL1RKHS d ha` is characteristic on $\mathbb{R}^d$. -/
theorem isCharacteristic_laplacianL1RKHS (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsCharacteristic (LaplacianL1RKHS d ha) :=
  (isC0Universal_laplacianL1RKHS d ha).isCharacteristic

/-- For `d ≥ 1`, `PaperLib.RKHS.LaplacianL1RKHS d ha` is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_laplacianL1RKHS (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    ¬ FiniteDimensional ℝ (LaplacianL1RKHS d ha) :=
  have := infinite_euclideanSpace d
  not_finiteDimensional_of_isC0Universal (isC0Universal_laplacianL1RKHS d ha)

/-- Universal $L^2(\rho)$-density on arbitrary subsets $E \subseteq \mathbb{R}^d$. -/
theorem denseRange_toL2CLM_laplacianL1RKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_restrictSpace_of_bdd_diag
      (stronglyMeasurable_scalarFeatureMap_restrictSpace
        (continuous_scalarFeatureMap_laplacianL1RKHS d ha) E) (C := 1)
      (fun _ ↦ by rw [scalarKernel_laplacianL1RKHS_apply, laplacianL1KernelFun_self]) ρ)) :=
  denseRange_toL2CLM_restrictSpace_of_isC0Universal (isC0Universal_laplacianL1RKHS d ha) E _

/-- Characteristicness on arbitrary subsets $E \subseteq \mathbb{R}^d$. -/
theorem isCharacteristic_laplacianL1RKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E] :
    IsCharacteristic (RestrictSpace (LaplacianL1RKHS d ha) E) :=
  isCharacteristic_restrictSpace (isCharacteristic_laplacianL1RKHS d ha)
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel (isC0Kernel_laplacianL1RKHS d ha)) E

/-- Infinite-dimensionality on arbitrary infinite subsets $E \subseteq \mathbb{R}^d$. -/
theorem not_finiteDimensional_laplacianL1RKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    (E : Set (EuclideanSpace ℝ (Fin d))) [MeasurableSpace E] [BorelSpace E] [Infinite E] :
    ¬ FiniteDimensional ℝ (RestrictSpace (LaplacianL1RKHS d ha) E) :=
  not_finiteDimensional_restrictSpace_of_isC0Universal (isC0Universal_laplacianL1RKHS d ha) E

/-- Closed-subset restriction preserves $C_0(E)$-kernel membership. -/
theorem isC0Kernel_laplacianL1RKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E) :
    IsC0Kernel (RestrictSpace (LaplacianL1RKHS d ha) E) :=
  isC0Kernel_restrictSpace hE (isC0Kernel_laplacianL1RKHS d ha)

/-- Closed-subset restriction preserves $C_0(E)$-universality. -/
theorem isC0Universal_laplacianL1RKHS_restrictSpace (d : ℕ) {a : ℝ} (ha : 0 < a)
    {E : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace E] [BorelSpace E] (hE : IsClosed E) :
    IsC0Universal (RestrictSpace (LaplacianL1RKHS d ha) E) :=
  isC0Universal_restrictSpace hE (isC0Universal_laplacianL1RKHS d ha)

end LaplacianL1

/-! ### 3. Multivariate $\ell^2$-Laplacian RKHS on finite-dimensional inner-product spaces -/

section LaplacianL2

/-- The **$\ell^2$-Laplacian kernel** $k_{\ell^2, a}(x, y) \coloneqq \exp(-a \|x - y\|)$ on `V`. -/
noncomputable def laplacianL2KernelFun {V : Type*} [NormedAddCommGroup V]
    (a : ℝ) (x y : V) : ℝ := Real.exp (-(a * ‖x - y‖))

/-- Definitional formula for `PaperLib.RKHS.laplacianL2KernelFun`. -/
theorem laplacianL2KernelFun_def {V : Type*} [NormedAddCommGroup V]
    (a : ℝ) (x y : V) : laplacianL2KernelFun a x y = Real.exp (-(a * ‖x - y‖)) := by rfl

@[simp]
theorem laplacianL2KernelFun_self {V : Type*} [NormedAddCommGroup V]
    (a : ℝ) (x : V) : laplacianL2KernelFun a x x = 1 := by simp [laplacianL2KernelFun]

/-- Strict positivity $k_{\ell^2, a}(x, y) > 0$. -/
theorem laplacianL2KernelFun_pos {V : Type*} [NormedAddCommGroup V]
    (a : ℝ) (x y : V) : 0 < laplacianL2KernelFun a x y := Real.exp_pos _

/-- Symmetry $k_{\ell^2, a}(x, y) = k_{\ell^2, a}(y, x)$. -/
theorem laplacianL2KernelFun_comm {V : Type*} [NormedAddCommGroup V]
    (a : ℝ) (x y : V) : laplacianL2KernelFun a x y = laplacianL2KernelFun a y x := by
  simp [laplacianL2KernelFun, norm_sub_rev]

private noncomputable def l2SubordinatorMeasure (a : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure fun t : ℝ ↦ Real.exp (-(a * t ^ (1 / 2 : ℝ)))

private lemma isCCM_exp_neg_mul_sqrt {a : ℝ} (ha : 0 < a) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi fun t : ℝ ↦ Real.exp (-(a * t ^ (1 / 2 : ℝ))) := by
  simpa only [neg_mul] using TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
    ha.le (by positivity) (by norm_num)

private lemma isProbabilityMeasure_l2SubordinatorMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (l2SubordinatorMeasure a) :=
  TauCeti.isProbabilityMeasure_bernsteinMeasure (isCCM_exp_neg_mul_sqrt ha)
    (by rw [Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero])

private lemma pos_l2SubordinatorMeasure_Ioi_zero {a : ℝ} (ha : 0 < a) :
    0 < l2SubordinatorMeasure a (Set.Ioi 0) := by
  have := isProbabilityMeasure_l2SubordinatorMeasure ha
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae : ∀ᵐ t ∂(l2SubordinatorMeasure a), t = 0 := by
    rw [ae_iff, show {t : ℝ≥0 | ¬ t = 0} = Set.Ioi (0 : ℝ≥0) from by ext t; simp [pos_iff_ne_zero],
      h0]
  have hcongr : (fun t : ℝ≥0 ↦ Real.exp (-(1 * (t : ℝ)))) =ᵐ[l2SubordinatorMeasure a]
      fun _ ↦ (1 : ℝ) := hae.mono fun t ht ↦ by simp [ht]
  have hlap1 : TauCeti.laplaceTransform (l2SubordinatorMeasure a) 1 = 1 := by
    rw [TauCeti.laplaceTransform_apply, integral_congr_ae hcongr, integral_const, smul_eq_mul,
      mul_one]; simp [measureReal_def]
  have hlap2 : TauCeti.laplaceTransform (l2SubordinatorMeasure a) 1 = Real.exp (-a) := by
    rw [l2SubordinatorMeasure, TauCeti.laplaceTransform_bernsteinMeasure
      (isCCM_exp_neg_mul_sqrt ha) zero_le_one, Real.one_rpow, mul_one]
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]

private noncomputable def l2SubordMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ≥0 × V) : V := (Real.sqrt (2 * (p.1 : ℝ)) / (2 * Real.pi)) • p.2

private lemma continuous_l2SubordMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Continuous (l2SubordMap V) :=
  ((Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_subtype_val.comp continuous_fst))).div_const _).smul continuous_snd

private noncomputable def laplacianL2BochnerMeasure (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    (a : ℝ) : Measure V := ((l2SubordinatorMeasure a).prod (stdGaussian V)).map (l2SubordMap V)

private lemma integral_fourierAtom_laplacianL2BochnerMeasure {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) (z : V) :
    ∫ q, TauCeti.fourierAtom z q ∂(laplacianL2BochnerMeasure V a) =
      (Real.exp (-(a * ‖z‖)) : ℂ) := by
  have := isProbabilityMeasure_l2SubordinatorMeasure ha
  have hint : Integrable (fun p : ℝ≥0 × V ↦ TauCeti.fourierAtom z (l2SubordMap V p))
      ((l2SubordinatorMeasure a).prod (stdGaussian V)) := Integrable.of_bound
    ((TauCeti.continuous_fourierAtom z).comp (continuous_l2SubordMap V)).aestronglyMeasurable
    1 (Eventually.of_forall fun p ↦ (TauCeti.norm_fourierAtom z (l2SubordMap V p)).le)
  have hinner (t : ℝ≥0) :
      (∫ q : V, TauCeti.fourierAtom z (l2SubordMap V (t, q)) ∂(stdGaussian V)) =
        (Real.exp (-((t : ℝ) * ‖z‖ ^ 2)) : ℂ) := by
    rw [show (fun q : V ↦ TauCeti.fourierAtom z (l2SubordMap V (t, q))) =
      fun q ↦ TauCeti.fourierAtom z ((Real.sqrt (2 * (t : ℝ)) / (2 * Real.pi)) • q) from rfl,
      ← integral_map (continuous_const_smul _).measurable.aemeasurable
        (TauCeti.continuous_fourierAtom z).aestronglyMeasurable,
      TauCeti.integral_fourierAtom_map_smul_stdGaussian t.coe_nonneg z]
    push_cast; rfl
  rw [laplacianL2BochnerMeasure, integral_map (continuous_l2SubordMap V).measurable.aemeasurable
    (TauCeti.continuous_fourierAtom z).aestronglyMeasurable,
    integral_prod (fun p : ℝ≥0 × V ↦ TauCeti.fourierAtom z (l2SubordMap V p)) hint]
  simp_rw [hinner, integral_complex_ofReal]; congr 1
  rw [show (∫ t : ℝ≥0, Real.exp (-((t : ℝ) * ‖z‖ ^ 2)) ∂(l2SubordinatorMeasure a)) =
      TauCeti.laplaceTransform (l2SubordinatorMeasure a) (‖z‖ ^ 2) from by
        rw [TauCeti.laplaceTransform_apply]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [mul_comm]),
    l2SubordinatorMeasure, TauCeti.laplaceTransform_bernsteinMeasure
      (isCCM_exp_neg_mul_sqrt ha) (sq_nonneg ‖z‖),
    ← Real.rpow_natCast, Nat.cast_two, ← Real.rpow_mul (norm_nonneg z)]
  norm_num

section LaplacianL2FiniteDim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The $\ell^2$-Laplacian kernel on `V` is positive semidefinite for `0 < a`. -/
theorem posSemidef_laplacianL2KernelFun {a : ℝ} (ha : 0 < a) :
    Matrix.PosSemidef (laplacianL2KernelFun (V := V) a) :=
  have := isProbabilityMeasure_l2SubordinatorMeasure ha
  have : IsFiniteMeasure (laplacianL2BochnerMeasure V a) := Measure.isFiniteMeasure_map _ _
  posSemidef_of_bochnerRep (laplacianL2BochnerMeasure V a)
    (fun z : V ↦ Real.exp (-(a * ‖z‖)))
    fun z ↦ (integral_fourierAtom_laplacianL2BochnerMeasure ha z).symm

/-- The Bochner spectral measure of the $\ell^2$-Laplacian kernel on `V` has full support. -/
theorem support_bochnerMeasure_laplacianL2 {a : ℝ} (ha : 0 < a) :
    (TauCeti.bochnerMeasure fun z : V ↦ (Real.exp (-(a * ‖z‖)) : ℂ)).support = Set.univ := by
  have := isProbabilityMeasure_l2SubordinatorMeasure ha
  have : IsFiniteMeasure (laplacianL2BochnerMeasure V a) := Measure.isFiniteMeasure_map _ _
  rw [(TauCeti.eq_bochnerMeasure (laplacianL2BochnerMeasure V a)
    fun z ↦ (integral_fourierAtom_laplacianL2BochnerMeasure ha z).symm).symm]
  have hη_supp : ((l2SubordinatorMeasure a).support ∩ Set.Ioi 0).Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : Set.Ioi (0 : ℝ≥0) ⊆ (l2SubordinatorMeasure a).supportᶜ := fun t ht hmem ↦
      (Set.eq_empty_iff_forall_notMem.mp h_empty t ⟨hmem, ht⟩).elim
    have hle := measure_mono (μ := l2SubordinatorMeasure a) hsub
    rw [MeasureTheory.Measure.measure_compl_support] at hle
    exact (pos_l2SubordinatorMeasure_Ioi_zero ha).not_ge hle
  obtain ⟨t₀, ht₀_supp, ht₀_pos⟩ := hη_supp
  let c₀ := Real.sqrt (2 * (t₀ : ℝ)) / (2 * Real.pi)
  have hc₀_pos : 0 < c₀ := div_pos (Real.sqrt_pos.mpr (mul_pos two_pos
    (NNReal.coe_pos.mpr ht₀_pos))) (mul_pos two_pos Real.pi_pos)
  ext v₀; simp only [Set.mem_univ, iff_true]; rw [MeasureTheory.Measure.mem_support_iff_forall]
  intro U hU_nhds; obtain ⟨U₀, hU₀_sub, hU₀_open, hv₀_mem⟩ := mem_nhds_iff.mp hU_nhds
  have hmap_pt : l2SubordMap V (t₀, c₀⁻¹ • v₀) = v₀ := by
    change c₀ • (c₀⁻¹ • v₀) = v₀; rw [smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul]
  obtain ⟨A, B, hA_open, hB_open, ht₀_A, hq₀_B, hAB_sub⟩ := isOpen_prod_iff.mp
    (hU₀_open.preimage (continuous_l2SubordMap V)) t₀ (c₀⁻¹ • v₀) (by simp [hmap_pt, hv₀_mem])
  have hA_pos : 0 < l2SubordinatorMeasure a A :=
    (MeasureTheory.Measure.mem_support_iff_forall _).mp ht₀_supp A (hA_open.mem_nhds ht₀_A)
  have hB_pos : 0 < stdGaussian V B := (MeasureTheory.Measure.mem_support_iff_forall _).mp
    (TauCeti.Probability.support_stdGaussian V ▸ Set.mem_univ _) B (hB_open.mem_nhds hq₀_B)
  refine (ENNReal.mul_pos hA_pos.ne' hB_pos.ne').trans_le ?_
  rw [← Measure.prod_prod]
  refine (measure_mono hAB_sub).trans ?_
  rw [← Measure.map_apply (continuous_l2SubordMap V).measurable hU₀_open.measurableSet,
    ← laplacianL2BochnerMeasure]
  exact measure_mono hU₀_sub

/-- The $\ell^2$-Laplacian kernel on `V` is $c_0$-universal (`IsC0UniversalKernel`). -/
theorem isC0UniversalKernel_laplacianL2KernelFun {a : ℝ} (ha : 0 < a) :
    IsC0UniversalKernel (laplacianL2KernelFun (V := V) a) :=
  isC0UniversalKernel_translationInvariant_of_support_eq_univ
    (by fun_prop) (posSemidef_laplacianL2KernelFun ha) (support_bochnerMeasure_laplacianL2 ha)

end LaplacianL2FiniteDim

/-- Operator-valued $\ell^2$-Laplacian kernel matrix on `V`. -/
noncomputable def laplacianL2KernelMatrix (V : Type*) [NormedAddCommGroup V]
    {a : ℝ} (_ : 0 < a) : Matrix V V (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ laplacianL2KernelFun a x y • ContinuousLinearMap.id ℝ ℝ

/-- Definitional formula for `PaperLib.RKHS.laplacianL2KernelMatrix`. -/
theorem laplacianL2KernelMatrix_def (V : Type*) [NormedAddCommGroup V]
    {a : ℝ} (ha : 0 < a) : laplacianL2KernelMatrix V ha =
      Matrix.of fun x y ↦ laplacianL2KernelFun a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

@[simp]
theorem laplacianL2KernelMatrix_apply (V : Type*) [NormedAddCommGroup V]
    {a : ℝ} (ha : 0 < a) (x y : V) : laplacianL2KernelMatrix V ha x y =
      laplacianL2KernelFun a x y • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- `PaperLib.RKHS.laplacianL2KernelMatrix V ha` is positive semidefinite. -/
theorem posSemidef_laplacianL2KernelMatrix (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : (laplacianL2KernelMatrix V ha).PosSemidef :=
  posSemidef_scalarIdCLM (posSemidef_laplacianL2KernelFun ha)

/-- The **multivariate $\ell^2$-Laplacian RKHS** on `V` for parameter `0 < a`. -/
@[expose] noncomputable def LaplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : Type _ :=
  @_root_.RKHS.OfKernel ℝ _ V ℝ _ _ _
    (laplacianL2KernelMatrix V ha) ⟨posSemidef_laplacianL2KernelMatrix V ha⟩

noncomputable instance instNormedAddCommGroupLaplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : NormedAddCommGroup (LaplacianL2RKHS V ha) := by
  let _ : Fact (laplacianL2KernelMatrix V ha).PosSemidef :=
    ⟨posSemidef_laplacianL2KernelMatrix V ha⟩
  exact inferInstanceAs (NormedAddCommGroup (_root_.RKHS.OfKernel (laplacianL2KernelMatrix V ha)))

noncomputable instance instInnerProductSpaceLaplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : InnerProductSpace ℝ (LaplacianL2RKHS V ha) := by
  let _ : Fact (laplacianL2KernelMatrix V ha).PosSemidef :=
    ⟨posSemidef_laplacianL2KernelMatrix V ha⟩
  exact inferInstanceAs
    (InnerProductSpace ℝ (_root_.RKHS.OfKernel (laplacianL2KernelMatrix V ha)))

noncomputable instance instCompleteSpaceLaplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : CompleteSpace (LaplacianL2RKHS V ha) := by
  let _ : Fact (laplacianL2KernelMatrix V ha).PosSemidef :=
    ⟨posSemidef_laplacianL2KernelMatrix V ha⟩
  exact inferInstanceAs (CompleteSpace (_root_.RKHS.OfKernel (laplacianL2KernelMatrix V ha)))

noncomputable instance instRKHSLaplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) : _root_.RKHS ℝ (LaplacianL2RKHS V ha) V ℝ := by
  let _ : Fact (laplacianL2KernelMatrix V ha).PosSemidef :=
    ⟨posSemidef_laplacianL2KernelMatrix V ha⟩
  exact inferInstanceAs
    (_root_.RKHS ℝ (_root_.RKHS.OfKernel (laplacianL2KernelMatrix V ha)) V ℝ)

private lemma kernel_laplacianL2RKHS (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) :
    _root_.RKHS.kernel (LaplacianL2RKHS V ha) = laplacianL2KernelMatrix V ha := by
  let _ : Fact (laplacianL2KernelMatrix V ha).PosSemidef :=
    ⟨posSemidef_laplacianL2KernelMatrix V ha⟩
  change _root_.RKHS.kernel (𝕜 := ℝ)
      (_root_.RKHS.OfKernel (laplacianL2KernelMatrix V ha)) =
    laplacianL2KernelMatrix V ha
  exact _root_.RKHS.OfKernel.kernel_ofKernel

section LaplacianL2RKHSTheory

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scalar reproducing kernel of `PaperLib.RKHS.LaplacianL2RKHS V ha`. -/
theorem scalarKernel_laplacianL2RKHS {a : ℝ} (ha : 0 < a) :
    scalarKernel (LaplacianL2RKHS V ha) = laplacianL2KernelFun a := by
  ext x y
  rw [_root_.RKHS.scalarKernel_def, kernel_laplacianL2RKHS,
    laplacianL2KernelMatrix_apply]
  simp

/-- Pointwise evaluation of `RKHS.scalarKernel (PaperLib.RKHS.LaplacianL2RKHS V ha)`. -/
theorem scalarKernel_laplacianL2RKHS_apply {a : ℝ} (ha : 0 < a) (x y : V) :
    scalarKernel (LaplacianL2RKHS V ha) x y = laplacianL2KernelFun a x y :=
  congr_fun₂ (scalarKernel_laplacianL2RKHS V ha) x y

/-- Every feature vector of `PaperLib.RKHS.LaplacianL2RKHS V ha` has unit norm. -/
theorem norm_scalarFeatureMap_laplacianL2RKHS {a : ℝ} (ha : 0 < a) (x : V) :
    ‖scalarFeatureMap (LaplacianL2RKHS V ha) x‖ = 1 := by
  rw [norm_scalarFeatureMap, scalarKernel_laplacianL2RKHS_apply,
    laplacianL2KernelFun_self, Real.sqrt_one]

/-- The canonical feature map of `PaperLib.RKHS.LaplacianL2RKHS V ha` is continuous. -/
theorem continuous_scalarFeatureMap_laplacianL2RKHS {a : ℝ} (ha : 0 < a) :
    Continuous (scalarFeatureMap (LaplacianL2RKHS V ha)) :=
  continuous_scalarFeatureMap_of_eq (scalarKernel_laplacianL2RKHS V ha) (by
    change Continuous fun p : V × V ↦ Real.exp (-(a * ‖p.1 - p.2‖)); fun_prop)

/-- Typeclass witness that `PaperLib.RKHS.LaplacianL2RKHS V ha` is separable. -/
instance instSeparableSpaceLaplacianL2RKHS {a : ℝ} (ha : 0 < a) :
    TopologicalSpace.SeparableSpace (LaplacianL2RKHS V ha) :=
  separableSpace_of_continuous_scalarFeatureMap (continuous_scalarFeatureMap_laplacianL2RKHS V ha)

/-- `PaperLib.RKHS.LaplacianL2RKHS V ha` is a $C_0(V)$-kernel RKHS. -/
theorem isC0Kernel_laplacianL2RKHS {a : ℝ} (ha : 0 < a) : IsC0Kernel (LaplacianL2RKHS V ha) :=
  isC0Kernel_of_translationInvariant (scalarKernel_laplacianL2RKHS_apply V ha)
    (by fun_prop) (tendsto_exp_neg_mul_norm_cocompact ha)

/-- `PaperLib.RKHS.LaplacianL2RKHS V ha` is $C_0(V)$-universal. -/
theorem isC0Universal_laplacianL2RKHS {a : ℝ} (ha : 0 < a) :
    IsC0Universal (LaplacianL2RKHS V ha) :=
  isC0Universal_of_translationInvariant_support_eq_univ
    (scalarKernel_laplacianL2RKHS_apply V ha) (by fun_prop)
    (tendsto_exp_neg_mul_norm_cocompact ha) (support_bochnerMeasure_laplacianL2 ha)

/-- Universal $L^2(\rho)$-density of `PaperLib.RKHS.LaplacianL2RKHS V ha`. -/
theorem denseRange_toL2CLM_laplacianL2RKHS {a : ℝ} (ha : 0 < a)
    (ρ : Measure V) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel
      (isC0Kernel_laplacianL2RKHS V ha) ρ)) :=
  (isC0Universal_laplacianL2RKHS V ha).denseRange_toL2CLM ρ

/-- `PaperLib.RKHS.LaplacianL2RKHS V ha` is characteristic on `V`. -/
theorem isCharacteristic_laplacianL2RKHS {a : ℝ} (ha : 0 < a) :
    IsCharacteristic (LaplacianL2RKHS V ha) :=
  (isC0Universal_laplacianL2RKHS V ha).isCharacteristic

/-- For `[Nontrivial V]`, `PaperLib.RKHS.LaplacianL2RKHS V ha` is infinite-dimensional over
`ℝ`. -/
theorem not_finiteDimensional_laplacianL2RKHS [Nontrivial V] {a : ℝ} (ha : 0 < a) :
    ¬ FiniteDimensional ℝ (LaplacianL2RKHS V ha) :=
  have := infinite_of_nontrivial_normedSpace (V := V)
  not_finiteDimensional_of_isC0Universal (isC0Universal_laplacianL2RKHS V ha)

/-- Universal $L^2(\rho)$-density on arbitrary subsets $E \subseteq V$. -/
theorem denseRange_toL2CLM_laplacianL2RKHS_restrictSpace {a : ℝ} (ha : 0 < a)
    (E : Set V) [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_restrictSpace_of_bdd_diag
      (stronglyMeasurable_scalarFeatureMap_restrictSpace
        (continuous_scalarFeatureMap_laplacianL2RKHS V ha) E) (C := 1)
      (fun _ ↦ by rw [scalarKernel_laplacianL2RKHS_apply, laplacianL2KernelFun_self]) ρ)) :=
  denseRange_toL2CLM_restrictSpace_of_isC0Universal (isC0Universal_laplacianL2RKHS V ha) E _

/-- Characteristicness on arbitrary subsets $E \subseteq V$. -/
theorem isCharacteristic_laplacianL2RKHS_restrictSpace {a : ℝ} (ha : 0 < a)
    (E : Set V) [MeasurableSpace E] [BorelSpace E] :
    IsCharacteristic (RestrictSpace (LaplacianL2RKHS V ha) E) :=
  isCharacteristic_restrictSpace (isCharacteristic_laplacianL2RKHS V ha)
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel (isC0Kernel_laplacianL2RKHS V ha)) E

/-- Infinite-dimensionality on arbitrary infinite subsets $E \subseteq V$. -/
theorem not_finiteDimensional_laplacianL2RKHS_restrictSpace {a : ℝ} (ha : 0 < a)
    (E : Set V) [MeasurableSpace E] [BorelSpace E] [Infinite E] :
    ¬ FiniteDimensional ℝ (RestrictSpace (LaplacianL2RKHS V ha) E) :=
  not_finiteDimensional_restrictSpace_of_isC0Universal (isC0Universal_laplacianL2RKHS V ha) E

/-- Closed-subset restriction preserves $C_0(E)$-kernel membership. -/
theorem isC0Kernel_laplacianL2RKHS_restrictSpace {a : ℝ} (ha : 0 < a)
    {E : Set V} (hE : IsClosed E) : IsC0Kernel (RestrictSpace (LaplacianL2RKHS V ha) E) :=
  isC0Kernel_restrictSpace hE (isC0Kernel_laplacianL2RKHS V ha)

/-- Closed-subset restriction preserves $C_0(E)$-universality. -/
theorem isC0Universal_laplacianL2RKHS_restrictSpace {a : ℝ} (ha : 0 < a)
    {E : Set V} [MeasurableSpace E] [BorelSpace E] (hE : IsClosed E) :
    IsC0Universal (RestrictSpace (LaplacianL2RKHS V ha) E) :=
  isC0Universal_restrictSpace hE (isC0Universal_laplacianL2RKHS V ha)

end LaplacianL2RKHSTheory

end LaplacianL2

end PaperLib.RKHS
