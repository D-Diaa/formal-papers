/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# Gaussian Radial Basis Function Kernels and Steinwart–Hush–Scovel Reproducing Kernel Theory

This module develops the functional-analytic and harmonic-analytic theory of Gaussian radial basis
function (RBF) kernels and their reproducing kernel Hilbert spaces (RKHSs) under standard Lean
axioms (`I. Steinwart, D. Hush, C. Scovel, IEEE Trans. Inform. Theory 52 (2006), 4635–4643`):

1. **Gaussian RBF kernels, strict positive definiteness, and 1D convolution semigroup**:
   `RKHS.gaussianRBFKernel` and `RKHS.gaussianRBFKernelOn` on any real inner-product space `E`,
   symmetry, normalization, positivity, boundedness, continuity, positive semidefiniteness
   (`RKHS.posSemidef_gaussianRBFKernel`), strict positive definiteness `Matrix.IsStrictlyPosDef`
   for `σ ≠ 0` (`RKHS.isStrictlyPosDef_gaussianRBFKernel`), and the 1D convolution formula
   `RKHS.integral_gaussianRBFKernel_mul`.
2. **Explicit 1D Steinwart–Hush–Scovel `ℓ²(ℕ, ℝ)` feature map, real-analyticity, and isometric
   restriction**: `RKHS.gaussianRBFFeature`, `RKHS.gaussianRBFFeatureVec`, entire power-series
   real-analyticity of all functions in any scalar RKHS with kernel `gaussianRBFKernel σ`, and
   evaluation-preserving linear isometric equivalence `H_R ≃ₗᵢ[ℝ] H_X` on subsets `X : Set ℝ` with
   `(interior X).Nonempty` (`RKHS.gaussianRBFLinearIsometryEquivRestrict`,
   `RKHS.exists_linearIsometryEquiv_gaussianRBF_restrict`, `RKHS.gaussianRBFOfKernelEquivRestrict`).
3. **Fourier cosine representation, bandwidth Loewner monotonicity, nested RKHS inclusions, and
   sharpness**: 1D and `d`-dimensional Fourier representations, Loewner monotonicity of
   `(σ₂ / σ₁) ^ d • k_{σ₁} - k_{σ₂}` for `0 < σ₁ ≤ σ₂`, unique inclusions `J : H₂ →L[ℝ] H₁` with
   `‖J‖ ≤ √((σ₂ / σ₁) ^ d)`, non-injective restriction at `{0}`, critical threshold
   `k_{σ₁}(·, 0) ∈ H_{σ₂}(ℝ) ↔ σ₂ < √2 * σ₁`, and strict nestedness `H_{σ₂}(ℝ) ⊊ H_{σ₁}(ℝ)`.

## Main declarations

* `RKHS.gaussianRBFKernel`, `RKHS.gaussianRBFKernelOn`, `RKHS.posSemidef_gaussianRBFKernel`,
  `RKHS.isStrictlyPosDef_gaussianRBFKernel`, `RKHS.isStrictlyPosDef_gaussianRBFKernel_real`,
  `RKHS.isStrictlyPosDef_gaussianRBFKernel_euclideanSpace`, `RKHS.integral_gaussianRBFKernel_mul`.
* `RKHS.gaussianRBFFeature`, `RKHS.summable_gaussianRBFFeature_sq`,
  `RKHS.tsum_gaussianRBFFeature_sq`, `RKHS.tsum_gaussianRBFFeature_mul`,
  `RKHS.gaussianRBFFeatureVec`, `RKHS.inner_gaussianRBFFeatureVec`,
  `RKHS.analyticOnNhd_inner_gaussianRBFFeatureVec`,
  `RKHS.eq_zero_of_inner_gaussianRBFFeatureVec_eq_zero_on`,
  `RKHS.analyticOnNhd_of_rkhs_gaussianRBFKernel`, `RKHS.pullbackKer_gaussianRBFKernel_eq_bot`,
  `RKHS.gaussianRBFLinearIsometryEquivRestrict`,
  `RKHS.exists_linearIsometryEquiv_gaussianRBF_restrict`, `RKHS.gaussianRBFOfKernelEquivRestrict`.
* `RKHS.gaussianRBFKernel_eq_fourier_cos_integral`,
  `RKHS.posSemidef_div_smul_gaussianRBFKernel_sub`,
  `RKHS.posSemidef_pow_div_smul_gaussianRBFKernel_sub_finrank`,
  `RKHS.existsUnique_clm_gaussianRBFKernel_le`,
  `RKHS.existsUnique_clm_gaussianRBFKernel_finrank_le`.
* `RKHS.gaussianRBFFeature_one_zero`, `RKHS.gaussianRBFFeature_one_mem_rkhs`,
  `RKHS.not_injective_restrict_singleton_zero_gaussianRBF`,
  `RKHS.exists_coe_eq_gaussianRBFKernel_center_zero_iff`,
  `RKHS.exists_strict_inclusion_witness_gaussianRBFKernel_of_lt`,
  `RKHS.not_exists_posSemidef_smul_gaussianRBFKernel_sub_of_lt`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open ComplexConjugate
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace Matrix NNReal Topology

namespace RKHS

/-! ### 1. Gaussian RBF Kernel, Strict Positive Definiteness, and Convolution Semigroup -/

section GaussianRBFDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Gaussian radial basis function (RBF) kernel `k_σ(x, y) = exp (- ‖x - y‖ ^ 2 / σ ^ 2)`
with bandwidth parameter `σ : ℝ` on a seminormed additive commutative group `E`. -/
def gaussianRBFKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)

/-- Explicit equational unfolding of `RKHS.gaussianRBFKernel`. -/
theorem gaussianRBFKernel_def (σ : ℝ) :
    gaussianRBFKernel (E := E) σ = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

/-- Pointwise evaluation formula for `RKHS.gaussianRBFKernel`. -/
@[simp, grind =]
theorem gaussianRBFKernel_apply (σ : ℝ) (x y : E) :
    gaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

/-- Restriction of `RKHS.gaussianRBFKernel σ` to a subset `X : Set E`. -/
def gaussianRBFKernelOn (σ : ℝ) (X : Set E) (x y : X) : ℝ :=
  gaussianRBFKernel σ (x : E) (y : E)

/-- Explicit equational unfolding of `RKHS.gaussianRBFKernelOn`. -/
theorem gaussianRBFKernelOn_def (σ : ℝ) (X : Set E) :
    gaussianRBFKernelOn σ X = fun x y : X ↦ gaussianRBFKernel σ (x : E) (y : E) := by rfl

/-- Pointwise evaluation formula for `RKHS.gaussianRBFKernelOn`. -/
@[simp, grind =]
theorem gaussianRBFKernelOn_apply (σ : ℝ) (X : Set E) (x y : X) :
    gaussianRBFKernelOn σ X x y = gaussianRBFKernel σ (x : E) (y : E) := by rfl

/-- Symmetry of the Gaussian RBF kernel: `k_σ(x, y) = k_σ(y, x)`. -/
theorem gaussianRBFKernel_symm (σ : ℝ) (x y : E) :
    gaussianRBFKernel σ x y = gaussianRBFKernel σ y x := by
  rw [gaussianRBFKernel_apply, gaussianRBFKernel_apply, norm_sub_rev]

/-- Diagonal normalization of the Gaussian RBF kernel: `k_σ(x, x) = 1` for all `x` and `σ`. -/
@[grind =]
theorem gaussianRBFKernel_self (σ : ℝ) (x : E) :
    gaussianRBFKernel σ x x = 1 := by simp [gaussianRBFKernel_apply]

/-- Strict positivity of every entry of the Gaussian RBF kernel: `0 < k_σ(x, y)`. -/
theorem gaussianRBFKernel_pos (σ : ℝ) (x y : E) : 0 < gaussianRBFKernel σ x y := Real.exp_pos _

/-- Nonnegativity of every entry of the Gaussian RBF kernel: `0 ≤ k_σ(x, y)`. -/
theorem gaussianRBFKernel_nonneg (σ : ℝ) (x y : E) : 0 ≤ gaussianRBFKernel σ x y :=
  (gaussianRBFKernel_pos σ x y).le

/-- Unit upper bound on the Gaussian RBF kernel: `k_σ(x, y) ≤ 1`. -/
theorem gaussianRBFKernel_le_one (σ : ℝ) (x y : E) : gaussianRBFKernel σ x y ≤ 1 := by
  rw [gaussianRBFKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

/-- Uniform absolute-value bound `|k_σ(x, y)| ≤ 1` for all `x, y : E`. -/
theorem abs_gaussianRBFKernel_le_one (σ : ℝ) (x y : E) : |gaussianRBFKernel σ x y| ≤ 1 := by
  rw [abs_of_pos (gaussianRBFKernel_pos σ x y)]
  exact gaussianRBFKernel_le_one σ x y

/-- Joint continuity of `(x, y) ↦ gaussianRBFKernel σ x y` on `E × E`. -/
theorem continuous_gaussianRBFKernel (σ : ℝ) :
    Continuous (Function.uncurry (gaussianRBFKernel (E := E) σ)) := by
  have h : Function.uncurry (gaussianRBFKernel (E := E) σ) =
      fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / σ ^ 2) := rfl
  rw [h]; fun_prop

/-- Joint continuity of `(x, y) ↦ gaussianRBFKernelOn σ X x y` on `X × X`. -/
theorem continuous_gaussianRBFKernelOn (σ : ℝ) (X : Set E) :
    Continuous (Function.uncurry (gaussianRBFKernelOn σ X)) := by
  have h : Function.uncurry (gaussianRBFKernelOn σ X) =
      (Function.uncurry (gaussianRBFKernel (E := E) σ)) ∘
        fun p : X × X ↦ ((p.1 : E), (p.2 : E)) := rfl
  rw [h]
  exact (continuous_gaussianRBFKernel σ).comp
    (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')

end GaussianRBFDefs

section PosSemidefAndStrict

/-- Factorization of the Gaussian RBF kernel on a real inner-product space into diagonal Gaussian
weights and the exponential inner-product kernel:
`k_σ(x, y) = exp(-‖x‖²/σ²) * exp(2⟪x, y⟫/σ²) * exp(-‖y‖²/σ²)`. -/
theorem gaussianRBFKernel_eq_mul_exp_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (x y : E) :
    gaussianRBFKernel σ x y =
      Real.exp (-‖x‖ ^ 2 / σ ^ 2) * Real.exp (2 * ⟪x, y⟫_ℝ / σ ^ 2) *
        Real.exp (-‖y‖ ^ 2 / σ ^ 2) := by
  rw [gaussianRBFKernel_apply, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1; ring

/-- On any real pre-inner-product space `E` and for any `σ : ℝ` (in particular `σ ≠ 0`), the
Gaussian RBF kernel `gaussianRBFKernel σ` is positive semidefinite. -/
theorem posSemidef_gaussianRBFKernel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) :
    Matrix.PosSemidef (gaussianRBFKernel (E := E) σ) := by
  have hc : (0 : ℝ) ≤ 2 / σ ^ 2 := by positivity
  have hgram : Matrix.PosSemidef (fun x y : E ↦ (2 / σ ^ 2) * ⟪x, y⟫_ℝ) :=
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := (id : E → E)) (fun _ _ ↦ rfl)).smul hc
  have hexp : Matrix.PosSemidef (fun x y : E ↦ Real.exp (2 * ⟪x, y⟫_ℝ / σ ^ 2)) := by
    have heq : (fun x y : E ↦ Real.exp ((2 / σ ^ 2) * ⟪x, y⟫_ℝ)) =
        fun x y : E ↦ Real.exp (2 * ⟪x, y⟫_ℝ / σ ^ 2) := by ext x y; ring_nf
    exact heq ▸ hgram.real_exp
  let w : E → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / σ ^ 2)
  have hw : Matrix.PosSemidef (fun x y : E ↦ w x * w y) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := w) fun x y ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hfun : (fun x y : E ↦ Real.exp (2 * ⟪x, y⟫_ℝ / σ ^ 2) * (w x * w y)) =
      gaussianRBFKernel (E := E) σ := by
    ext x y; rw [gaussianRBFKernel_eq_mul_exp_inner]; ring
  exact hfun ▸ hexp.hadamard hw

/-- Restriction of `gaussianRBFKernel σ` to any subset `X : Set E` is positive semidefinite. -/
theorem posSemidef_gaussianRBFKernelOn {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (X : Set E) :
    Matrix.PosSemidef (gaussianRBFKernelOn σ X) :=
  (posSemidef_gaussianRBFKernel (E := E) σ).submatrix (Subtype.val : X → E)

private lemma isStrictlyPosDef_gaussianRBFKernel_finiteDimensional {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernel (E := V) σ) := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  set b : ℝ := 1 / σ ^ 2
  have hb : 0 < b := div_pos zero_lt_one (sq_pos_of_ne_zero hσ)
  let F : V → ℂ := fun v ↦ ((Real.exp (-‖v‖ ^ 2 / σ ^ 2) : ℝ) : ℂ)
  have hF_psd : TauCeti.IsPositiveDefiniteSub F := by
    refine TauCeti.IsPositiveDefiniteSub.of_posSemidef ?_
    have heq : (fun x y : V ↦ F (x - y)) = fun x y : V ↦ (gaussianRBFKernel σ x y : ℂ) := by
      ext x y; simp [F, gaussianRBFKernel_apply]
    rw [heq]
    exact (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mpr (posSemidef_gaussianRBFKernel σ)
  have hF_cont : Continuous F := by
    change Continuous (fun v : V ↦ ((Real.exp (-‖v‖ ^ 2 / σ ^ 2) : ℝ) : ℂ)); fun_prop
  have hF_int : Integrable F := by
    have hb_re : 0 < ((b : ℂ)).re := by rwa [Complex.ofReal_re]
    have hre : Integrable (fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2)) := by
      refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb_re 0 0).norm.congr
        (ae_of_all _ fun v ↦ ?_)
      simp only [zero_mul, add_zero, Complex.norm_exp]; congr 1
      have hexp : -(b : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, Complex.ofReal_re]
    have hcongr : (fun v : V ↦ Real.exp (-‖v‖ ^ 2 / σ ^ 2)) =
        fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2) := by ext v; dsimp [b]; congr 1; ring
    exact (hcongr ▸ hre).ofReal
  have hstrict_sub : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    hF_psd.isStrictlyPositiveDefiniteSub_of_integrable hF_cont hF_int ⟨0, by simp [F]⟩
  rw [← Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)]
  have heq : (fun x y : V ↦ ((gaussianRBFKernel σ x y : ℝ) : ℂ)) = fun x y : V ↦ F (x - y) := by
    ext x y; simp [F, gaussianRBFKernel_apply]
  exact heq.symm ▸ TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict_sub

/-- **Strict positive definiteness of the Gaussian RBF kernel**: on any real inner-product space
`E` (finite- or infinite-dimensional) and for any `σ ≠ 0` (in particular for `0 < σ`), the Gaussian
RBF kernel `gaussianRBFKernel σ` is strictly positive definite. -/
theorem isStrictlyPosDef_gaussianRBFKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernel (E := E) σ) := by
  rw [Matrix.isStrictlyPosDef_iff]
  refine ⟨(posSemidef_gaussianRBFKernel σ).isHermitian, fun n x hx ↦ ?_⟩
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have _ : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let xW : Fin n → W := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hxW : Function.Injective xW := fun i j hij ↦ hx (congrArg Subtype.val hij)
  have hW := (isStrictlyPosDef_gaussianRBFKernel_finiteDimensional (V := W) hσ).posDef_submatrix hxW
  have hmat : (Matrix.of fun i j : Fin n ↦ gaussianRBFKernel σ (xW i) (xW j)) =
      Matrix.of fun i j : Fin n ↦ gaussianRBFKernel σ (x i) (x j) := by
    ext i j; simp only [Matrix.of_apply, gaussianRBFKernel_apply]; rfl
  exact hmat ▸ hW

/-- Restriction of `gaussianRBFKernel σ` to any subset `X : Set E` of a real inner-product space
is strictly positive definite whenever `σ ≠ 0`. -/
theorem isStrictlyPosDef_gaussianRBFKernelOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ ≠ 0) (X : Set E) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernelOn σ X) :=
  (isStrictlyPosDef_gaussianRBFKernel (E := E) hσ).comp_injective Subtype.coe_injective

/-- For `0 < σ`, the 1D Gaussian RBF kernel `gaussianRBFKernel σ` on `ℝ` is strictly positive
definite. -/
theorem isStrictlyPosDef_gaussianRBFKernel_real {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernel (E := ℝ) σ) :=
  isStrictlyPosDef_gaussianRBFKernel hσ.ne'

/-- For `0 < σ` and `d : ℕ`, the Gaussian RBF kernel `gaussianRBFKernel σ` on
`EuclideanSpace ℝ (Fin d)` is strictly positive definite. -/
theorem isStrictlyPosDef_gaussianRBFKernel_euclideanSpace (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernel (E := EuclideanSpace ℝ (Fin d)) σ) :=
  isStrictlyPosDef_gaussianRBFKernel hσ.ne'

/-- **1D Gaussian RBF convolution identity**: for `0 < σ₁`, `0 < σ₂`, and `z, w : ℝ`,
`∫ x, k_{σ₁}(x, z) k_{σ₂}(x, w) = √π * (σ₁ σ₂ / √(σ₁² + σ₂²)) * k_{√(σ₁² + σ₂²)}(z, w)`. -/
theorem integral_gaussianRBFKernel_mul {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (z w : ℝ) :
    (∫ x : ℝ, gaussianRBFKernel σ₁ x z * gaussianRBFKernel σ₂ x w) =
      Real.sqrt Real.pi * (σ₁ * σ₂ / Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) *
        gaussianRBFKernel (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) z w := by
  set S : ℝ := σ₁ ^ 2 + σ₂ ^ 2
  have hS : 0 < S := by positivity
  set a : ℝ := S / (σ₁ ^ 2 * σ₂ ^ 2)
  set m : ℝ := (σ₂ ^ 2 * z + σ₁ ^ 2 * w) / S
  have h1 : σ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₁.ne'
  have h2 : σ₂ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₂.ne'
  have h3 : S ≠ 0 := hS.ne'
  have hident (x : ℝ) : gaussianRBFKernel σ₁ x z * gaussianRBFKernel σ₂ x w =
      gaussianRBFKernel (Real.sqrt S) z w * Real.exp (-a * (x - m) ^ 2) := by
    simp only [gaussianRBFKernel_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hS.le,
      ← Real.exp_add]
    congr 1; dsimp [a, m, S] at h3 ⊢; field_simp; ring
  simp_rw [hident]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) m,
    integral_gaussian a]
  have hdiv : Real.pi / a = Real.pi * ((σ₁ * σ₂ / Real.sqrt S) ^ 2) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt hS.le]; field_simp
  rw [hdiv, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq (div_nonneg (mul_nonneg hσ₁.le hσ₂.le) (Real.sqrt_nonneg S))]
  ring

end PosSemidefAndStrict

/-! ### 2. Explicit 1D Steinwart–Hush–Scovel `ℓ²(ℕ, ℝ)` Feature Map & Analytic Restriction -/

section SHSFeatureMap

/-- The 1D Steinwart–Hush–Scovel explicit Taylor feature functions (`n : ℕ`, bandwidth `σ : ℝ`):
`Φ_{σ, n}(x) = exp(-x² / σ²) * ((√2 / σ)^n / √(n!)) * x^n`. -/
def gaussianRBFFeature (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / σ ^ 2) * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n

/-- Explicit equational unfolding of `RKHS.gaussianRBFFeature`. -/
theorem gaussianRBFFeature_def (σ : ℝ) (n : ℕ) (x : ℝ) :
    gaussianRBFFeature σ n x =
      Real.exp (-x ^ 2 / σ ^ 2) *
        ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n := by rfl

/-- Pointwise evaluation formula for `RKHS.gaussianRBFFeature`. -/
@[simp, grind =]
theorem gaussianRBFFeature_apply (σ : ℝ) (n : ℕ) (x : ℝ) :
    gaussianRBFFeature σ n x =
      Real.exp (-x ^ 2 / σ ^ 2) *
        ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n := by rfl

private lemma gaussianRBFFeature_mul_eq (σ : ℝ) (n : ℕ) (x y : ℝ) :
    gaussianRBFFeature σ n x * gaussianRBFFeature σ n y =
      Real.exp (-x ^ 2 / σ ^ 2) * Real.exp (-y ^ 2 / σ ^ 2) *
        ((2 * x * y / σ ^ 2) ^ n / (n.factorial : ℝ)) := by
  rw [gaussianRBFFeature_apply, gaussianRBFFeature_apply]
  have hfact : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = (n.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hpow : (Real.sqrt 2 / σ) ^ n * (Real.sqrt 2 / σ) ^ n * x ^ n * y ^ n =
      (2 * x * y / σ ^ 2) ^ n := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1
    calc (Real.sqrt 2 / σ) * (Real.sqrt 2 / σ) * x * y
        = (Real.sqrt 2 * Real.sqrt 2) * x * y / σ ^ 2 := by ring
      _ = 2 * x * y / σ ^ 2 := by rw [Real.mul_self_sqrt (by positivity)]
  calc (Real.exp (-x ^ 2 / σ ^ 2) * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n) *
        (Real.exp (-y ^ 2 / σ ^ 2) * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * y ^ n)
      = Real.exp (-x ^ 2 / σ ^ 2) * Real.exp (-y ^ 2 / σ ^ 2) *
          (((Real.sqrt 2 / σ) ^ n * (Real.sqrt 2 / σ) ^ n * x ^ n * y ^ n) /
            (Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) := by ring
    _ = Real.exp (-x ^ 2 / σ ^ 2) * Real.exp (-y ^ 2 / σ ^ 2) *
          ((2 * x * y / σ ^ 2) ^ n / (n.factorial : ℝ)) := by rw [hpow, hfact]

private lemma hasSum_exp_div_factorial (z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun _ ↦ rfl

/-- Exact `HasSum` expansion of the product of Steinwart–Hush–Scovel features:
`∑_{n=0}^∞ Φ_{σ, n}(x) Φ_{σ, n}(y) = gaussianRBFKernel σ x y`. -/
theorem hasSum_gaussianRBFFeature_mul (σ : ℝ) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ gaussianRBFFeature σ n x * gaussianRBFFeature σ n y)
      (gaussianRBFKernel σ x y) := by
  have hexp := (hasSum_exp_div_factorial (2 * x * y / σ ^ 2)).mul_left
    (Real.exp (-x ^ 2 / σ ^ 2) * Real.exp (-y ^ 2 / σ ^ 2))
  have hval : Real.exp (-x ^ 2 / σ ^ 2) * Real.exp (-y ^ 2 / σ ^ 2) *
      Real.exp (2 * x * y / σ ^ 2) = gaussianRBFKernel σ x y := by
    rw [gaussianRBFKernel_apply, Real.norm_eq_abs, sq_abs, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hval] at hexp
  exact hexp.congr_fun fun n ↦ gaussianRBFFeature_mul_eq σ n x y

/-- Square-summability of the 1D Steinwart–Hush–Scovel feature sequence at every `x : ℝ`. -/
theorem summable_gaussianRBFFeature_sq (σ : ℝ) (x : ℝ) :
    Summable (fun n : ℕ ↦ gaussianRBFFeature σ n x ^ 2) := by
  simpa only [sq] using (hasSum_gaussianRBFFeature_mul σ x x).summable

/-- Unit `ℓ²` norm identity `∑' n, Φ_{σ, n}(x)^2 = 1` for all `σ` and `x : ℝ`. -/
theorem tsum_gaussianRBFFeature_sq (σ : ℝ) (x : ℝ) :
    (∑' n : ℕ, gaussianRBFFeature σ n x ^ 2) = 1 := by
  simpa only [sq, gaussianRBFKernel_self] using (hasSum_gaussianRBFFeature_mul σ x x).tsum_eq

/-- Kernel series identity `∑' n, Φ_{σ, n}(x) Φ_{σ, n}(y) = gaussianRBFKernel σ x y` on `ℝ`. -/
theorem tsum_gaussianRBFFeature_mul (σ : ℝ) (x y : ℝ) :
    (∑' n : ℕ, gaussianRBFFeature σ n x * gaussianRBFFeature σ n y) =
      gaussianRBFKernel σ x y :=
  (hasSum_gaussianRBFFeature_mul σ x y).tsum_eq

/-- Bundled Steinwart–Hush–Scovel `ℓ²(ℕ, ℝ)` feature map `x ↦ (Φ_{σ, n}(x))_{n ∈ ℕ}`. -/
def gaussianRBFFeatureVec (σ : ℝ) (x : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ gaussianRBFFeature σ n x,
    (memℓp_gen_iff (by norm_num)).mpr <|
      (summable_gaussianRBFFeature_sq σ x).congr fun n ↦ by
        change (gaussianRBFFeature σ n x) ^ 2 = ‖gaussianRBFFeature σ n x‖ ^ (2 : ℝ)
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩

/-- Coordinate evaluation of `RKHS.gaussianRBFFeatureVec`. -/
@[simp, grind =]
theorem gaussianRBFFeatureVec_apply (σ : ℝ) (x : ℝ) (n : ℕ) :
    gaussianRBFFeatureVec σ x n = gaussianRBFFeature σ n x := by rfl

/-- Inner product of two `ℓ²(ℕ, ℝ)` feature vectors recovers `gaussianRBFKernel σ x y`. -/
@[simp]
theorem inner_gaussianRBFFeatureVec (σ : ℝ) (x y : ℝ) :
    ⟪gaussianRBFFeatureVec σ x, gaussianRBFFeatureVec σ y⟫_ℝ = gaussianRBFKernel σ x y := by
  rw [lp.inner_eq_tsum]
  have hcongr : (fun n : ℕ ↦ ⟪gaussianRBFFeatureVec σ x n, gaussianRBFFeatureVec σ y n⟫_ℝ) =
      fun n : ℕ ↦ gaussianRBFFeature σ n x * gaussianRBFFeature σ n y := by
    ext n; simp [RCLike.inner_apply, mul_comm]
  rw [hcongr, tsum_gaussianRBFFeature_mul]

/-- Every `gaussianRBFFeatureVec σ x` has unit norm in `ℓ²(ℕ, ℝ)`. -/
@[simp]
theorem norm_gaussianRBFFeatureVec (σ : ℝ) (x : ℝ) : ‖gaussianRBFFeatureVec σ x‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_gaussianRBFFeatureVec, gaussianRBFKernel_self, Real.sqrt_one]

/-- Coefficient sequence `a_n(c) = c_n * ((√2 / σ)^n / √(n!))` of the entire power-series factor
associated with `c : ℓ²(ℕ, ℝ)`. -/
def gaussianRBFSeriesCoeff (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : ℝ :=
  c n * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ))

@[simp, grind =]
theorem gaussianRBFSeriesCoeff_apply (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    gaussianRBFSeriesCoeff σ c n =
      c n * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) := by rfl

private lemma summable_lp_sq (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun n : ℕ ↦ (c n) ^ 2) :=
  ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp c)).congr fun _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]

/-- Absolute summability of `∑' n, ‖gaussianRBFSeriesCoeff σ c n‖ * r ^ n` for every `r ≥ 0` and
`c : ℓ²(ℕ, ℝ)`. -/
theorem summable_norm_gaussianRBFSeriesCoeff_mul_pow (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2)
    (r : ℝ≥0) :
    Summable (fun n : ℕ ↦ ‖gaussianRBFSeriesCoeff σ c n‖ * (r : ℝ) ^ n) := by
  let b : ℕ → ℝ := fun n ↦ (|(Real.sqrt 2 / σ) * (r : ℝ)| ^ 2) ^ n / (n.factorial : ℝ)
  have hb : Summable b := (hasSum_exp_div_factorial (|(Real.sqrt 2 / σ) * (r : ℝ)| ^ 2)).summable
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_lp_sq c).add hb).mul_left (1 / 2))
  have hnorm : ‖gaussianRBFSeriesCoeff σ c n‖ * (r : ℝ) ^ n =
      |c n| * (|(Real.sqrt 2 / σ) * (r : ℝ)| ^ n / Real.sqrt (n.factorial : ℝ)) := by
    rw [gaussianRBFSeriesCoeff_apply, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, mul_pow, abs_of_nonneg r.coe_nonneg]
    ring
  rw [hnorm]
  set u : ℝ := |c n|
  set v : ℝ := |(Real.sqrt 2 / σ) * (r : ℝ)| ^ n / Real.sqrt (n.factorial : ℝ)
  have hv_sq : v ^ 2 = b n := by
    dsimp [v, b]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
  nlinarith [sq_nonneg (u - v), hv_sq, sq_abs (c n)]

/-- Infinite radius of convergence (`radius = ⊤`) of the scalar formal multilinear series with
coefficients `gaussianRBFSeriesCoeff σ c`. -/
theorem radius_ofScalars_gaussianRBFSeriesCoeff_eq_top (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    (FormalMultilinearSeries.ofScalars ℝ (gaussianRBFSeriesCoeff σ c)).radius = ⊤ :=
  FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      summable_norm_gaussianRBFSeriesCoeff_mul_pow σ c r

/-- `HasFPowerSeriesOnBall` on `⊤` around `0` for `x ↦ ∑' n, gaussianRBFSeriesCoeff σ c n * x ^ n`.
-/
theorem hasFPowerSeriesOnBall_gaussianRBFSeries (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ ∑' n : ℕ, gaussianRBFSeriesCoeff σ c n * x ^ n)
      (FormalMultilinearSeries.ofScalars ℝ (gaussianRBFSeriesCoeff σ c)) 0 ⊤ := by
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℝ (gaussianRBFSeriesCoeff σ c)).radius := by
    rw [radius_ofScalars_gaussianRBFSeriesCoeff_eq_top]; exact ENNReal.coe_lt_top
  have hp := (FormalMultilinearSeries.ofScalars ℝ
    (gaussianRBFSeriesCoeff σ c)).hasFPowerSeriesOnBall hr
  rw [radius_ofScalars_gaussianRBFSeriesCoeff_eq_top] at hp
  have hfun : (FormalMultilinearSeries.ofScalars ℝ (gaussianRBFSeriesCoeff σ c)).sum =
      fun x : ℝ ↦ ∑' n : ℕ, gaussianRBFSeriesCoeff σ c n * x ^ n := by
    ext x
    change FormalMultilinearSeries.ofScalarsSum (gaussianRBFSeriesCoeff σ c) x = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [smul_eq_mul]
  rwa [hfun] at hp

/-- The power-series factor `x ↦ ∑' n, gaussianRBFSeriesCoeff σ c n * x ^ n` is real-analytic on
all of `ℝ`. -/
theorem analyticOnNhd_gaussianRBFSeries (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ ∑' n : ℕ, gaussianRBFSeriesCoeff σ c n * x ^ n) Set.univ := by
  simpa [Metric.eball_top] using (hasFPowerSeriesOnBall_gaussianRBFSeries σ c).analyticOnNhd

/-- Factorization of the `ℓ²` feature readout `x ↦ ⟪c, Φ_σ(x)⟫_{ℓ²}` into `exp(-x²/σ²)` times an
entire power series:
`⟪c, Φ_σ(x)⟫ = exp(-x² / σ²) * ∑' n, c n * ((√2 / σ)^n / √(n!)) * x^n`. -/
theorem inner_gaussianRBFFeatureVec_eq_exp_mul_tsum (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ) :
    ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ =
      Real.exp (-x ^ 2 / σ ^ 2) *
        ∑' n : ℕ, c n * ((Real.sqrt 2 / σ) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n := by
  rw [lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, gaussianRBFFeatureVec_apply, gaussianRBFFeature_apply]
  ring

/-- Every `ℓ²` feature readout `x ↦ ⟪c, Φ_σ(x)⟫_{ℓ²}` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_inner_gaussianRBFFeatureVec (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ) Set.univ := by
  have heq : (fun x : ℝ ↦ ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ) =
      fun x : ℝ ↦ Real.exp (-x ^ 2 / σ ^ 2) *
        ∑' n : ℕ, gaussianRBFSeriesCoeff σ c n * x ^ n := by
    ext x
    simpa [gaussianRBFSeriesCoeff_apply] using inner_gaussianRBFFeatureVec_eq_exp_mul_tsum σ c x
  rw [heq]
  have hexp : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.exp (-x ^ 2 / σ ^ 2)) Set.univ := fun x _ ↦ by
    have hid : AnalyticAt ℝ (fun y : ℝ ↦ y) x := analyticAt_id
    have hquad : AnalyticAt ℝ (fun y : ℝ ↦ -(y ^ 2) * (σ ^ 2)⁻¹) x :=
      ((hid.pow 2).neg).mul analyticAt_const
    have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2 / σ ^ 2)) =
        fun y : ℝ ↦ Real.exp (-(y ^ 2) * (σ ^ 2)⁻¹) := by
      ext y; ring_nf
    exact hfun ▸ hquad.rexp'
  exact hexp.mul (analyticOnNhd_gaussianRBFSeries σ c)

/-- **Steinwart–Hush–Scovel uniqueness of `ℓ²` feature coefficients**: if `σ ≠ 0`,
`c : ℓ²(ℕ, ℝ)`, `X : Set ℝ` has nonempty interior, and `⟪c, Φ_σ(x)⟫ = 0` for all `x ∈ X`, then
`c = 0`. -/
theorem eq_zero_of_inner_gaussianRBFFeatureVec_eq_zero_on {σ : ℝ} (hσ : σ ≠ 0)
    {c : lp (fun _ : ℕ ↦ ℝ) 2} {X : Set ℝ} (hX : (interior X).Nonempty)
    (hzero : ∀ x ∈ X, ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ = 0) :
    c = 0 := by
  obtain ⟨x₀, hx₀⟩ := hX
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, gaussianRBFSeriesCoeff σ c n * x ^ n
  have hS_ev : S =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hx₀] with x hx
    have hval := hzero x (interior_subset hx)
    rw [inner_gaussianRBFFeatureVec_eq_exp_mul_tsum] at hval
    have hval' : Real.exp (-x ^ 2 / σ ^ 2) * S x = 0 := by
      simpa [S, gaussianRBFSeriesCoeff_apply] using hval
    exact (mul_eq_zero.mp hval').resolve_left (Real.exp_ne_zero _)
  have hS_all : EqOn S 0 Set.univ :=
    (analyticOnNhd_gaussianRBFSeries σ c).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ x₀) hS_ev
  have hp_zero : FormalMultilinearSeries.ofScalars ℝ (gaussianRBFSeriesCoeff σ c) = 0 :=
    (hasFPowerSeriesOnBall_gaussianRBFSeries σ c).hasFPowerSeriesAt.eq_zero_of_eventually
      (Eventually.of_forall fun x ↦ hS_all (mem_univ x))
  have hcoeff_zero : gaussianRBFSeriesCoeff σ c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).mp hp_zero
  ext n
  have hn := congrFun hcoeff_zero n
  rw [gaussianRBFSeriesCoeff_apply, Pi.zero_apply, mul_eq_zero] at hn
  refine hn.resolve_right (div_ne_zero ?_ ?_)
  · exact pow_ne_zero n (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hσ)
  · exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

end SHSFeatureMap

section AnalyticityAndIsometricRestriction

private def gaussianFeatureEvalCLM (σ : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] (ℝ → ℝ) :=
  ContinuousLinearMap.pi fun x : ℝ ↦ innerSL ℝ (gaussianRBFFeatureVec σ x)

private lemma gaussianFeatureEvalCLM_apply (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ) :
    gaussianFeatureEvalCLM σ c x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ := by
  change ⟪gaussianRBFFeatureVec σ x, c⟫_ℝ = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ
  exact real_inner_comm _ _

private def gaussianFeatureKer (σ : ℝ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (gaussianFeatureEvalCLM σ).ker

private lemma gaussianFeatureKer_def (σ : ℝ) :
    gaussianFeatureKer σ = (gaussianFeatureEvalCLM σ).ker := rfl

private instance instIsClosedGaussianFeatureKer (σ : ℝ) :
    IsClosed (gaussianFeatureKer σ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  (gaussianFeatureEvalCLM σ).isClosed_ker

private abbrev GaussianFeatureSpace (σ : ℝ) := lp (fun _ : ℕ ↦ ℝ) 2 ⧸ gaussianFeatureKer σ

private instance instRKHSGaussianFeatureSpace (σ : ℝ) :
    RKHS ℝ (GaussianFeatureSpace σ) ℝ ℝ where
  coeCLM := (gaussianFeatureKer σ).liftQL (gaussianFeatureEvalCLM σ)
    (by rw [gaussianFeatureKer_def])
  coeCLM_injective := fun _ _ hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((gaussianFeatureKer σ).liftQ
      (gaussianFeatureEvalCLM σ).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [gaussianFeatureKer_def])

private lemma gaussianFeatureSpace_mk_apply (σ : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ) :
    (Submodule.Quotient.mk c : GaussianFeatureSpace σ) x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ := by
  rw [← gaussianFeatureEvalCLM_apply σ c x]
  change ((gaussianFeatureKer σ).liftQL (gaussianFeatureEvalCLM σ)
    (by rw [gaussianFeatureKer_def]) (Submodule.Quotient.mk c)) x = _
  simp

private lemma kerFun_gaussianFeatureSpace_eq_mk (σ : ℝ) (x : ℝ) :
    kerFun (GaussianFeatureSpace σ) x 1 = Submodule.Quotient.mk (gaussianRBFFeatureVec σ x) := by
  let K := gaussianFeatureKer σ
  have hmem : gaussianRBFFeatureVec σ x ∈ Kᗮ := fun c hc ↦ by
    have hc' : gaussianFeatureEvalCLM σ c = 0 := LinearMap.mem_ker.mp hc
    have hx := congrFun hc' x
    rw [gaussianFeatureEvalCLM_apply, Pi.zero_apply] at hx
    exact hx
  rw [← K.quotientEquivOrthogonal_symm_eq_mk _ hmem,
    K.quotientEquivOrthogonal.eq_symm_apply, ext_iff_inner_right (𝕜 := ℝ)]
  rintro ⟨c, hc⟩
  rw [K.quotientEquivOrthogonal.inner_map_eq_flip,
    K.quotientEquivOrthogonal_symm_eq_mk, kerFun_inner, gaussianFeatureSpace_mk_apply,
    RCLike.inner_apply, conj_trivial, mul_one]
  exact real_inner_comm _ _

private lemma kernel_gaussianFeatureSpace_eq (σ : ℝ) (x y : ℝ) :
    kernel (GaussianFeatureSpace σ) x y =
      ContinuousLinearMap.mul ℝ ℝ (gaussianRBFKernel σ x y) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz : z = z • (1 : ℝ) := by simp
  conv_lhs => rw [hz]
  rw [map_smul, ← kerFun_apply, kerFun_gaussianFeatureSpace_eq_mk,
    gaussianFeatureSpace_mk_apply, real_inner_comm, inner_gaussianRBFFeatureVec,
    ContinuousLinearMap.mul_apply', smul_eq_mul, mul_comm]

/-- Helper converting scalar kernel agreement `∀ x y, kernel H x y 1 = k x y` on a real scalar RKHS
into operator-kernel equality `kernel H = positiveDefiniteKernelOperator k`. -/
theorem kernel_eq_positiveDefiniteKernelOperator_of_apply_one {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk : ∀ x y, kernel H x y 1 = k x y) :
    kernel H = TauCeti.positiveDefiniteKernelOperator k := by
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
  have hz : z = z • (1 : ℝ) := by simp
  conv_lhs => rw [hz]
  rw [map_smul, hk x y, TauCeti.positiveDefiniteKernelOperator_apply, smul_eq_mul, mul_comm]

/-- **Real-analyticity of functions in any 1D Gaussian RBF RKHS**: for any real scalar RKHS `H` on
`ℝ` whose reproducing kernel satisfies `∀ x y, kernel H x y 1 = gaussianRBFKernel σ x y`, every
`ψ : H` admits an `ℓ²(ℕ, ℝ)` coefficient vector `c` with `‖c‖ = ‖ψ‖` and
`ψ x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ` for all `x : ℝ`, and in particular `ψ` is real-analytic on
all of `ℝ` (`AnalyticOnNhd ℝ ψ Set.univ`). -/
theorem exists_lp_rep_and_analyticOnNhd_of_rkhs_gaussianRBFKernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y) (ψ : H) :
    (∃ c : lp (fun _ : ℕ ↦ ℝ) 2, ‖c‖ = ‖ψ‖ ∧ ∀ x : ℝ, ψ x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ) ∧
      AnalyticOnNhd ℝ (fun x : ℝ ↦ ψ x) Set.univ := by
  have hker_eq : kernel H = kernel (GaussianFeatureSpace σ) := by
    refine (kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker).trans ?_
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [kernel_gaussianFeatureSpace_eq, TauCeti.positiveDefiniteKernelOperator_apply,
      ContinuousLinearMap.mul_apply']
  let U : H ≃ₗᵢ[ℝ] GaussianFeatureSpace σ := equiv (H := H) (H' := GaussianFeatureSpace σ) hker_eq
  let K := gaussianFeatureKer σ
  let p : Kᗮ := K.quotientEquivOrthogonal (U ψ)
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := (p : lp (fun _ : ℕ ↦ ℝ) 2)
  have hmk : U ψ = Submodule.Quotient.mk c := by
    rw [← K.quotientEquivOrthogonal_symm_eq_mk c p.2]
    exact (K.quotientEquivOrthogonal.symm_apply_apply (U ψ)).symm
  have hc_norm : ‖c‖ = ‖ψ‖ := (K.quotientEquivOrthogonal.norm_map (U ψ)).trans (U.norm_map ψ)
  have hc_eval (x : ℝ) : ψ x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ := by
    rw [← congrFun (coe_equiv hker_eq ψ) x, hmk, gaussianFeatureSpace_mk_apply]
  exact ⟨⟨c, hc_norm, hc_eval⟩, funext hc_eval ▸ analyticOnNhd_inner_gaussianRBFFeatureVec σ c⟩

/-- Every function `ψ` in any real scalar RKHS `H` on `ℝ` with kernel `gaussianRBFKernel σ` is
real-analytic on `ℝ`. -/
theorem analyticOnNhd_of_rkhs_gaussianRBFKernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y) (ψ : H) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ ψ x) Set.univ :=
  (exists_lp_rep_and_analyticOnNhd_of_rkhs_gaussianRBFKernel hker ψ).2

/-- For any `X : Set ℝ` with `(interior X).Nonempty`, the restriction nullspace
`pullbackKer H (Subtype.val : X → ℝ)` of any real scalar RKHS `H` on `ℝ` with kernel
`gaussianRBFKernel σ` is `{0}` (`⊥`). -/
theorem pullbackKer_gaussianRBFKernel_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y)
    {X : Set ℝ} (hX : (interior X).Nonempty) :
    pullbackKer H (Subtype.val : X → ℝ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  obtain ⟨x₀, hx₀⟩ := hX
  have hev : (fun x : ℝ ↦ ψ x) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hx₀] with x hx
    exact mem_pullbackKer_iff.mp hψ ⟨x, interior_subset hx⟩
  have hall := (analyticOnNhd_of_rkhs_gaussianRBFKernel hker ψ
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀) hev
  exact RKHS.ext fun x ↦ by simpa using hall (mem_univ x)

/-- **Steinwart–Hush–Scovel isometric restriction equivalence**: for any real scalar RKHS `H_R` on
`ℝ` with kernel `gaussianRBFKernel σ`, any subset `X : Set ℝ` with `(interior X).Nonempty`, and any
real scalar RKHS `H_X` on `X` with kernel `gaussianRBFKernelOn σ X`, restriction `ψ ↦ ψ|_X` induces
a canonical linear isometric equivalence `H_R ≃ₗᵢ[ℝ] H_X` preserving pointwise evaluation. -/
def gaussianRBFLinearIsometryEquivRestrict {H_R H_X : Type*}
    [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R] [CompleteSpace H_R] [RKHS ℝ H_R ℝ ℝ]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {X : Set ℝ} [RKHS ℝ H_X X ℝ]
    {σ : ℝ} (hker_R : ∀ x y : ℝ, kernel H_R x y 1 = gaussianRBFKernel σ x y)
    (hker_X : ∀ x y : X, kernel H_X x y 1 = gaussianRBFKernel σ (x : ℝ) (y : ℝ))
    (hX : (interior X).Nonempty) :
    H_R ≃ₗᵢ[ℝ] H_X :=
  let hbot := pullbackKer_gaussianRBFKernel_eq_bot hker_R hX
  let e₁ : H_R ≃ₗᵢ[ℝ] RestrictSpace H_R X :=
    ((pullbackKer H_R (Subtype.val : X → ℝ)).quotientEquivOrthogonal.trans
      ((LinearIsometryEquiv.ofEq (pullbackKer H_R (Subtype.val : X → ℝ))ᗮ ⊤
        (by rw [hbot, Submodule.bot_orthogonal_eq_top])).trans
        { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl })).symm
  have hker_eq : kernel (RestrictSpace H_R X) = kernel H_X := by
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [kernel_pullbackSpace, kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker_R,
      kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker_X,
      TauCeti.positiveDefiniteKernelOperator_apply, TauCeti.positiveDefiniteKernelOperator_apply]
  e₁.trans (equiv hker_eq)

/-- Pointwise evaluation preservation for `RKHS.gaussianRBFLinearIsometryEquivRestrict`. -/
@[simp]
theorem gaussianRBFLinearIsometryEquivRestrict_apply {H_R H_X : Type*}
    [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R] [CompleteSpace H_R] [RKHS ℝ H_R ℝ ℝ]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {X : Set ℝ} [RKHS ℝ H_X X ℝ]
    {σ : ℝ} (hker_R : ∀ x y : ℝ, kernel H_R x y 1 = gaussianRBFKernel σ x y)
    (hker_X : ∀ x y : X, kernel H_X x y 1 = gaussianRBFKernel σ (x : ℝ) (y : ℝ))
    (hX : (interior X).Nonempty) (ψ : H_R) (x : X) :
    gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX ψ x = ψ (x : ℝ) := by
  let hbot := pullbackKer_gaussianRBFKernel_eq_bot hker_R hX
  let q : RestrictSpace H_R X ≃ₗᵢ[ℝ] H_R :=
    (pullbackKer H_R (Subtype.val : X → ℝ)).quotientEquivOrthogonal.trans
      ((LinearIsometryEquiv.ofEq (pullbackKer H_R (Subtype.val : X → ℝ))ᗮ ⊤
        (by rw [hbot, Submodule.bot_orthogonal_eq_top])).trans
        { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl })
  have hq_mk : q (Submodule.Quotient.mk ψ) = ψ := by
    have hmem : ψ ∈ (pullbackKer H_R (Subtype.val : X → ℝ))ᗮ := by
      rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
    rw [LinearIsometryEquiv.trans_apply,
      (pullbackKer H_R (Subtype.val : X → ℝ)).quotientEquivOrthogonal_mk ψ hmem]; rfl
  have hker_eq : kernel (RestrictSpace H_R X) = kernel H_X := by
    refine Matrix.ext fun a b ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [kernel_pullbackSpace, kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker_R,
      kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker_X,
      TauCeti.positiveDefiniteKernelOperator_apply, TauCeti.positiveDefiniteKernelOperator_apply]
  change equiv hker_eq (q.symm ψ) x = ψ (x : ℝ)
  rw [q.symm_apply_eq.mpr hq_mk.symm, congrFun (coe_equiv hker_eq (Submodule.Quotient.mk ψ)) x,
    pullbackSpace_mk_apply]

/-- Inner-product preservation for `RKHS.gaussianRBFLinearIsometryEquivRestrict`. -/
theorem inner_gaussianRBFLinearIsometryEquivRestrict {H_R H_X : Type*}
    [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R] [CompleteSpace H_R] [RKHS ℝ H_R ℝ ℝ]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {X : Set ℝ} [RKHS ℝ H_X X ℝ]
    {σ : ℝ} (hker_R : ∀ x y : ℝ, kernel H_R x y 1 = gaussianRBFKernel σ x y)
    (hker_X : ∀ x y : X, kernel H_X x y 1 = gaussianRBFKernel σ (x : ℝ) (y : ℝ))
    (hX : (interior X).Nonempty) (ψ φ : H_R) :
    ⟪gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX ψ,
      gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX φ⟫_ℝ = ⟪ψ, φ⟫_ℝ :=
  (gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX).inner_map_map ψ φ

/-- Existential statement of the Steinwart–Hush–Scovel isometric restriction theorem for arbitrary
scalar RKHSs `H_R` and `H_X` of `gaussianRBFKernel σ`. -/
theorem exists_linearIsometryEquiv_gaussianRBF_restrict {H_R H_X : Type*}
    [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R] [CompleteSpace H_R] [RKHS ℝ H_R ℝ ℝ]
    [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X] [CompleteSpace H_X]
    {X : Set ℝ} [RKHS ℝ H_X X ℝ]
    {σ : ℝ} (hker_R : ∀ x y : ℝ, kernel H_R x y 1 = gaussianRBFKernel σ x y)
    (hker_X : ∀ x y : X, kernel H_X x y 1 = gaussianRBFKernel σ (x : ℝ) (y : ℝ))
    (hX : (interior X).Nonempty) :
    ∃ e : H_R ≃ₗᵢ[ℝ] H_X, (∀ ψ (x : X), e ψ x = ψ (x : ℝ)) ∧
      ∀ ψ φ : H_R, ⟪e ψ, e φ⟫_ℝ = ⟪ψ, φ⟫_ℝ :=
  ⟨gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX,
    gaussianRBFLinearIsometryEquivRestrict_apply hker_R hker_X hX,
    inner_gaussianRBFLinearIsometryEquivRestrict hker_R hker_X hX⟩

/-- Specialization of `gaussianRBFLinearIsometryEquivRestrict` to Moore–Aronszajn `RKHS.OfKernel`
spaces `(posSemidef_gaussianRBFKernel σ).KolmogorovSpace` and
`(posSemidef_gaussianRBFKernelOn σ X).KolmogorovSpace`, together with pointwise evaluation
preservation under their canonical `RKHS.OfKernel` structures. -/
def gaussianRBFOfKernelEquivRestrict (σ : ℝ) {X : Set ℝ} (hX : (interior X).Nonempty) :
    (posSemidef_gaussianRBFKernel (E := ℝ) σ).KolmogorovSpace ≃ₗᵢ[ℝ]
      (posSemidef_gaussianRBFKernelOn σ X).KolmogorovSpace :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernel (E := ℝ) σ)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernel σ)⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernelOn σ X)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernelOn σ X)⟩
  gaussianRBFLinearIsometryEquivRestrict (σ := σ)
    (H_R := (posSemidef_gaussianRBFKernel (E := ℝ) σ).KolmogorovSpace)
    (H_X := (posSemidef_gaussianRBFKernelOn σ X).KolmogorovSpace)
    (fun x y ↦ by rw [OfKernel.kernel_ofKernel]; simp)
    (fun x y ↦ by rw [OfKernel.kernel_ofKernel]; simp) hX

/-- Evaluation preservation for `RKHS.gaussianRBFOfKernelEquivRestrict` at `x : X`. -/
theorem gaussianRBFOfKernelEquivRestrict_apply (σ : ℝ) {X : Set ℝ} (hX : (interior X).Nonempty)
    [hR : Fact (TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel (E := ℝ) σ)).PosSemidef]
    [hX_psd : Fact (TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernelOn σ X)).PosSemidef]
    (ψ : (posSemidef_gaussianRBFKernel (E := ℝ) σ).KolmogorovSpace) (x : X) :
    (gaussianRBFOfKernelEquivRestrict σ hX ψ :
      OfKernel (TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernelOn σ X))) x =
      (ψ : OfKernel (TauCeti.positiveDefiniteKernelOperator
        (gaussianRBFKernel (E := ℝ) σ))) (x : ℝ) := by
  let fR : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernel (E := ℝ) σ)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernel σ)⟩
  let fX : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernelOn σ X)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernelOn σ X)⟩
  have hfactR : hR = fR := Subsingleton.elim _ _
  have hfactX : hX_psd = fX := Subsingleton.elim _ _
  subst hfactR hfactX
  exact gaussianRBFLinearIsometryEquivRestrict_apply (σ := σ)
    (H_R := (posSemidef_gaussianRBFKernel (E := ℝ) σ).KolmogorovSpace)
    (H_X := (posSemidef_gaussianRBFKernelOn σ X).KolmogorovSpace)
    (fun a b ↦ by rw [OfKernel.kernel_ofKernel]; simp)
    (fun a b ↦ by rw [OfKernel.kernel_ofKernel]; simp) hX ψ x

end AnalyticityAndIsometricRestriction

/-! ### 3. Bandwidth Loewner Monotonicity & Nested RKHS Inclusions -/

section BandwidthMonotonicity

/-- **1D Fourier cosine representation of the Gaussian RBF kernel**: for `0 < σ` and `x, y : ℝ`,
`gaussianRBFKernel σ x y = (σ / (2 * √π)) * ∫ ξ, exp(-σ² ξ² / 4) * cos(ξ * (x - y))`. -/
theorem gaussianRBFKernel_eq_fourier_cos_integral {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    gaussianRBFKernel σ x y =
      (σ / (2 * Real.sqrt Real.pi)) *
        ∫ ξ : ℝ, Real.exp (-σ ^ 2 * ξ ^ 2 / 4) * Real.cos (ξ * (x - y)) := by
  set b : ℝ := σ ^ 2 / 4
  have hb : 0 < b := by positivity
  have hb_re : 0 < ((b : ℂ)).re := by rwa [Complex.ofReal_re]
  have hre := congrArg Complex.re (fourierIntegral_gaussian hb_re ((x - y : ℝ) : ℂ))
  have hlhs : (∫ ξ : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(b : ℂ) * (ξ : ℂ) ^ 2)).re =
      ∫ ξ : ℝ, Real.exp (-σ ^ 2 * ξ ^ 2 / 4) * Real.cos (ξ * (x - y)) := by
    have hint : Integrable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) *
          Complex.exp (-(b : ℂ) * (ξ : ℂ) ^ 2)) :=
      (integrable_cexp_quadratic hb_re (Complex.I * ((x - y : ℝ) : ℂ)) 0).congr
        (ae_of_all _ fun ξ ↦ by dsimp only; rw [add_zero, add_comm, Complex.exp_add])
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [RCLike.re_eq_complex_re]
    have h1 : Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ) =
        ((ξ * (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -(b : ℂ) * (ξ : ℂ) ^ 2 = ((-σ ^ 2 * ξ ^ 2 / 4 : ℝ) : ℂ) := by
      dsimp [b]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs : (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(((x - y : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ)))).re =
      (2 * Real.sqrt Real.pi / σ) * gaussianRBFKernel σ x y := by
    have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
        ((2 * Real.sqrt Real.pi / σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]
      congr 1; rw [← Real.sqrt_eq_rpow]
      have hdiv : Real.pi / b = Real.pi * ((2 / σ) ^ 2) := by dsimp [b]; field_simp; ring
      rw [hdiv, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
    have hexp : Complex.exp (-(((x - y : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ))) =
        (gaussianRBFKernel σ x y : ℂ) := by
      rw [gaussianRBFKernel_apply, Real.norm_eq_abs, sq_abs, Complex.ofReal_exp]
      congr 1
      have h4b : (4 : ℂ) * (b : ℂ) = ((σ ^ 2 : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
      rw [h4b]; push_cast; ring
    rw [hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hne : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  calc gaussianRBFKernel σ x y
      = (σ / (2 * Real.sqrt Real.pi)) *
          ((2 * Real.sqrt Real.pi / σ) * gaussianRBFKernel σ x y) := by field_simp [hσ.ne', hne]
    _ = (σ / (2 * Real.sqrt Real.pi)) *
          ∫ ξ : ℝ, Real.exp (-σ ^ 2 * ξ ^ 2 / 4) * Real.cos (ξ * (x - y)) := by rw [hre]

/-- Finite-dimensional Fourier cosine representation of `gaussianRBFKernel σ` on any
finite-dimensional real inner-product space `V` of rank `d = Module.finrank ℝ V` (`0 < σ`). -/
theorem gaussianRBFKernel_eq_fourier_cos_integral_finrank {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {σ : ℝ} (hσ : 0 < σ) (x y : V) :
    gaussianRBFKernel σ x y =
      (σ * Real.sqrt Real.pi) ^ Module.finrank ℝ V *
        ∫ ξ : V, Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) *
          Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by
  set b : ℝ := Real.pi ^ 2 * σ ^ 2
  have hb : 0 < b := by positivity
  have hb_re : 0 < ((b : ℂ)).re := by rwa [Complex.ofReal_re]
  have hre := congrArg Complex.re (GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V)
    hb_re (-2 * (Real.pi : ℂ) * Complex.I) (x - y))
  have hlhs : (∫ ξ : V, Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
      (-2 * (Real.pi : ℂ) * Complex.I) * (⟪x - y, ξ⟫_ℝ : ℂ))).re =
      ∫ ξ : V, Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) *
        Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by
    have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
      hb_re (-2 * (Real.pi : ℂ) * Complex.I) (x - y)
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [RCLike.re_eq_complex_re]
    have hsplit : -(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
        (-2 * (Real.pi : ℂ) * Complex.I) * (⟪x - y, ξ⟫_ℝ : ℂ) =
        ((-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) +
          ((-2 * Real.pi * ⟪x - y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by dsimp [b]; push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hcos : Real.cos (-2 * Real.pi * ⟪x - y, ξ⟫_ℝ) =
        Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by
      rw [show -2 * Real.pi * ⟪x - y, ξ⟫_ℝ = -(2 * Real.pi * ⟪x - y, ξ⟫_ℝ) by ring, Real.cos_neg]
    rw [hcos]
    ring
  set d : ℕ := Module.finrank ℝ V
  have hrhs : (((Real.pi : ℂ) / (b : ℂ)) ^ ((d : ℂ) / 2) *
      Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖x - y‖ : ℂ) ^ 2 / (4 * (b : ℂ)))).re =
      (1 / (σ * Real.sqrt Real.pi)) ^ d * gaussianRBFKernel σ x y := by
    have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ ((d : ℂ) / 2) =
        (((1 / (σ * Real.sqrt Real.pi)) ^ d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div,
        show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]
      congr 1
      have hdiv : Real.pi / b = (1 / (σ * Real.sqrt Real.pi)) ^ 2 := by
        dsimp [b]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hσ.ne']
      rw [hdiv, ← Real.rpow_natCast (1 / (σ * Real.sqrt Real.pi)) d,
        show ((1 / (σ * Real.sqrt Real.pi)) ^ (2 : ℕ) : ℝ) =
          (1 / (σ * Real.sqrt Real.pi)) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hexp : Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
        (‖x - y‖ : ℂ) ^ 2 / (4 * (b : ℂ))) = (gaussianRBFKernel σ x y : ℂ) := by
      rw [gaussianRBFKernel_apply, Complex.ofReal_exp]; congr 1; dsimp [b]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      have hnum : (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
        calc (-2 * (Real.pi : ℂ) * Complex.I) ^ 2
            = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = -4 * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hnum]; push_cast; field_simp [hpi, hσc]
    rw [hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hpos : (σ * Real.sqrt Real.pi) ^ d ≠ 0 := by positivity
  calc gaussianRBFKernel σ x y
      = (σ * Real.sqrt Real.pi) ^ d *
          ((1 / (σ * Real.sqrt Real.pi)) ^ d * gaussianRBFKernel σ x y) := by
        rw [one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    _ = (σ * Real.sqrt Real.pi) ^ d *
          ∫ ξ : V, Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) *
            Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) := by rw [hre]

/-- Any nonnegative integrable cosine-transform kernel
`(x, y) ↦ ∫ ξ : V, w ξ * cos (a * ⟪x - y, ξ⟫_ℝ)` on a real inner-product space `V` is positive
semidefinite. -/
private lemma posSemidef_integral_cos_inner {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {w : V → ℝ} (hw_nonneg : ∀ ξ, 0 ≤ w ξ) (hw_int : Integrable w μ) (a : ℝ) :
    Matrix.PosSemidef fun x y : V ↦ ∫ ξ : V, w ξ * Real.cos (a * ⟪x - y, ξ⟫_ℝ) ∂μ := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun x y ↦ ?_, fun v c ↦ ?_⟩
  · simp only [star_trivial]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [show a * ⟪y - x, ξ⟫_ℝ = -(a * ⟪x - y, ξ⟫_ℝ) by rw [← neg_sub x y, inner_neg_left]; ring,
      Real.cos_neg]
  · have hterm (i j : _) :
        star (c i) * (∫ ξ : V, w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ) * c j =
          ∫ ξ : V, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ := by
      rw [star_trivial, ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hint_ij (i j : _) :
        Integrable (fun ξ : V ↦ c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ)) μ := by
      have hmeas : Continuous (fun ξ : V ↦ Real.cos (a * ⟪v i - v j, ξ⟫_ℝ)) :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
      refine (hw_int.const_mul |c i * c j|).mono'
        ((hw_int.aestronglyMeasurable.const_mul (c i * c j)).mul hmeas.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nonneg ξ)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hw_nonneg ξ))
        (Real.abs_cos_le_one _)
    simp_rw [hterm]
    have hsum_int :
        (∑ i, ∑ j, ∫ ξ : V, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ) =
          ∫ ξ : V, ∑ i, ∑ j, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ := by
      calc (∑ i, ∑ j, ∫ ξ : V, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ)
          = ∑ i, ∫ ξ : V, ∑ j, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
        _ = ∫ ξ : V, ∑ i, ∑ j, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) ∂μ :=
            (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j).symm
    rw [hsum_int]
    refine integral_nonneg fun ξ ↦ ?_
    have hpoint : (∑ i, ∑ j, c i * c j * w ξ * Real.cos (a * ⟪v i - v j, ξ⟫_ℝ)) =
        w ξ * ((∑ i, c i * Real.cos (a * ⟪v i, ξ⟫_ℝ)) ^ 2 +
          (∑ i, c i * Real.sin (a * ⟪v i, ξ⟫_ℝ)) ^ 2) := by
      have hcos_sub (i j : _) : Real.cos (a * ⟪v i - v j, ξ⟫_ℝ) =
          Real.cos (a * ⟪v i, ξ⟫_ℝ) * Real.cos (a * ⟪v j, ξ⟫_ℝ) +
            Real.sin (a * ⟪v i, ξ⟫_ℝ) * Real.sin (a * ⟪v j, ξ⟫_ℝ) := by
        rw [inner_sub_left, mul_sub, Real.cos_sub]
      simp_rw [hcos_sub, sq, Finset.sum_mul_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hpoint]
    exact mul_nonneg (hw_nonneg ξ) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **1D Gaussian RBF Loewner bandwidth monotonicity**: for `0 < σ₁ ≤ σ₂`, the difference kernel
`(x, y) ↦ (σ₂ / σ₁) * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y` is positive semidefinite
on `ℝ`. -/
theorem posSemidef_div_smul_gaussianRBFKernel_sub {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    Matrix.PosSemidef fun x y : ℝ ↦
      (σ₂ / σ₁) * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hle
  let w : ℝ → ℝ := fun ξ ↦ (σ₂ / (2 * Real.sqrt Real.pi)) *
    (Real.exp (-σ₁ ^ 2 * ξ ^ 2 / 4) - Real.exp (-σ₂ ^ 2 * ξ ^ 2 / 4))
  have hw_nonneg (ξ : ℝ) : 0 ≤ w ξ :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by nlinarith [pow_le_pow_left₀ hσ₁.le hle 2, sq_nonneg ξ])))
  have hexp_int {σ : ℝ} (hσ : 0 < σ) : Integrable (fun ξ : ℝ ↦ Real.exp (-σ ^ 2 * ξ ^ 2 / 4)) :=
    (integrable_exp_neg_mul_sq (b := σ ^ 2 / 4) (by positivity)).congr
      (ae_of_all _ fun ξ ↦ by dsimp only; congr 1; ring)
  have hw_int : Integrable w := ((hexp_int hσ₁).sub (hexp_int hσ₂)).const_mul _
  have hpsd := posSemidef_integral_cos_inner (μ := volume) hw_nonneg hw_int 1
  have heq : (fun x y : ℝ ↦ ∫ ξ : ℝ, w ξ * Real.cos (1 * ⟪x - y, ξ⟫_ℝ)) =
      fun x y : ℝ ↦ (σ₂ / σ₁) * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y := by
    ext x y
    rw [gaussianRBFKernel_eq_fourier_cos_integral hσ₁ x y,
      gaussianRBFKernel_eq_fourier_cos_integral hσ₂ x y]
    have hscale : (σ₂ / σ₁) * (σ₁ / (2 * Real.sqrt Real.pi)) = σ₂ / (2 * Real.sqrt Real.pi) := by
      field_simp [hσ₁.ne']
    rw [← mul_assoc, hscale, ← mul_sub]
    have hcos_int {σ : ℝ} (hσ : 0 < σ) :
        Integrable (fun ξ : ℝ ↦ Real.exp (-σ ^ 2 * ξ ^ 2 / 4) * Real.cos (ξ * (x - y))) := by
      refine (hexp_int hσ).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    rw [← integral_sub (hcos_int hσ₁) (hcos_int hσ₂), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [one_mul, RCLike.inner_apply, conj_trivial]; dsimp [w]; ring
  exact heq ▸ hpsd

/-- **1D Gaussian RBF Loewner bandwidth monotonicity on arbitrary subsets `X : Set ℝ`**:
for `0 < σ₁ ≤ σ₂` and any `X : Set ℝ`,
`(x, y) ↦ (σ₂ / σ₁) * gaussianRBFKernelOn σ₁ X x y - gaussianRBFKernelOn σ₂ X x y` is positive
semidefinite. -/
theorem posSemidef_div_smul_gaussianRBFKernelOn_sub {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂)
    (X : Set ℝ) :
    Matrix.PosSemidef fun x y : X ↦
      (σ₂ / σ₁) * gaussianRBFKernelOn σ₁ X x y - gaussianRBFKernelOn σ₂ X x y :=
  (posSemidef_div_smul_gaussianRBFKernel_sub hσ₁ hle).submatrix (Subtype.val : X → ℝ)

/-- **Multivariate Gaussian RBF Loewner bandwidth monotonicity**: on any finite-dimensional real
inner-product space `V` of dimension `d = Module.finrank ℝ V` and for `0 < σ₁ ≤ σ₂`,
`(x, y) ↦ (σ₂ / σ₁) ^ d * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y` is positive
semidefinite on `V` (and hence on any subset `X : Set V`). -/
theorem posSemidef_pow_div_smul_gaussianRBFKernel_sub_finrank {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    Matrix.PosSemidef fun x y : V ↦
      (σ₂ / σ₁) ^ Module.finrank ℝ V * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hle
  set d : ℕ := Module.finrank ℝ V
  let w : V → ℝ := fun ξ ↦ (σ₂ * Real.sqrt Real.pi) ^ d *
    (Real.exp (-Real.pi ^ 2 * σ₁ ^ 2 * ‖ξ‖ ^ 2) - Real.exp (-Real.pi ^ 2 * σ₂ ^ 2 * ‖ξ‖ ^ 2))
  have hw_nonneg (ξ : V) : 0 ≤ w ξ :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by nlinarith [pow_le_pow_left₀ hσ₁.le hle 2,
        (by positivity : 0 ≤ Real.pi ^ 2 * ‖ξ‖ ^ 2)])))
  have hexp_int {σ : ℝ} (hσ : 0 < σ) :
      Integrable (fun ξ : V ↦ Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2)) := by
    set b : ℝ := Real.pi ^ 2 * σ ^ 2
    have hb_re : 0 < ((b : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb_re 0 0).norm.congr
      (ae_of_all _ fun ξ ↦ ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]; congr 1
    have hcast : -(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 =
        ((-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hw_int : Integrable w := ((hexp_int hσ₁).sub (hexp_int hσ₂)).const_mul _
  have hpsd := posSemidef_integral_cos_inner (μ := volume) hw_nonneg hw_int (2 * Real.pi)
  have heq : (fun x y : V ↦ ∫ ξ : V, w ξ * Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ)) =
      fun x y : V ↦ (σ₂ / σ₁) ^ d * gaussianRBFKernel σ₁ x y - gaussianRBFKernel σ₂ x y := by
    ext x y
    rw [gaussianRBFKernel_eq_fourier_cos_integral_finrank hσ₁ x y,
      gaussianRBFKernel_eq_fourier_cos_integral_finrank hσ₂ x y]
    have hscale : (σ₂ / σ₁) ^ d * (σ₁ * Real.sqrt Real.pi) ^ d =
        (σ₂ * Real.sqrt Real.pi) ^ d := by rw [← mul_pow]; congr 1; field_simp [hσ₁.ne']
    rw [← mul_assoc, hscale, ← mul_sub]
    have hcos_int {σ : ℝ} (hσ : 0 < σ) : Integrable (fun ξ : V ↦
        Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) * Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ)) := by
      have hcont : Continuous (fun ξ : V ↦ Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ)) :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
      refine (hexp_int hσ).mono'
        ((hexp_int hσ).aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    rw [← integral_sub (hcos_int hσ₁) (hcos_int hσ₂), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp [w]; ring)
  exact heq ▸ hpsd

private lemma posSemidef_smul_kernel_sub_of_scalar {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {k₁ k₂ : X → X → ℝ} (hk₁ : ∀ x y, kernel H₁ x y 1 = k₁ x y)
    (hk₂ : ∀ x y, kernel H₂ x y 1 = k₂ x y) {c : ℝ}
    (hpsd : Matrix.PosSemidef fun x y : X ↦ c ^ 2 * k₁ x y - k₂ x y) :
    ((c : ℝ) ^ 2 • kernel H₁ - kernel H₂).PosSemidef := by
  have hop := TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd
  have heq : TauCeti.positiveDefiniteKernelOperator (fun x y : X ↦ c ^ 2 * k₁ x y - k₂ x y) =
      (c : ℝ) ^ 2 • kernel H₁ - kernel H₂ := by
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
    have hz : z = z • (1 : ℝ) := by simp
    conv_rhs => rw [hz]
    rw [TauCeti.positiveDefiniteKernelOperator_apply, Matrix.sub_apply, Matrix.smul_apply,
      sub_apply, smul_apply, map_smul, map_smul, hk₁ x y, hk₂ x y, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  exact heq ▸ hop

/-- **Steinwart–Hush–Scovel 1D nested RKHS inclusion theorem** (pullback along any `φ : Y → ℝ`):
for `0 < σ₁ ≤ σ₂` and any real scalar RKHSs `H₁, H₂` on `Y` with kernels
`gaussianRBFKernel σ₁ (φ ·) (φ ·)` and `gaussianRBFKernel σ₂ (φ ·) (φ ·)`, there exists a unique
continuous linear map `J : H₂ →L[ℝ] H₁` preserving pointwise evaluation (`∀ ψ y, J ψ y = ψ y`), and
it satisfies `‖J‖ ≤ √(σ₂ / σ₁)` (`‖J ψ‖ ≤ √(σ₂ / σ₁) * ‖ψ‖`). -/
theorem existsUnique_clm_gaussianRBFKernel_pullback_le {Y H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Y ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Y ℝ]
    (φ : Y → ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂)
    (hk₁ : ∀ x y : Y, kernel H₁ x y 1 = gaussianRBFKernel σ₁ (φ x) (φ y))
    (hk₂ : ∀ x y : Y, kernel H₂ x y 1 = gaussianRBFKernel σ₂ (φ x) (φ y)) :
    ∃! J : H₂ →L[ℝ] H₁, (∀ ψ y, J ψ y = ψ y) ∧ ‖J‖ ≤ Real.sqrt (σ₂ / σ₁) := by
  have hpsd_sub : Matrix.PosSemidef fun x y : Y ↦
      (Real.sqrt (σ₂ / σ₁)) ^ 2 * gaussianRBFKernel σ₁ (φ x) (φ y) -
        gaussianRBFKernel σ₂ (φ x) (φ y) := by
    rw [Real.sq_sqrt (div_nonneg (hσ₁.le.trans hle) hσ₁.le)]
    exact (posSemidef_div_smul_gaussianRBFKernel_sub hσ₁ hle).submatrix φ
  exact existsUnique_clm_coe_eq_and_norm_le_of_posSemidef (Real.sqrt_nonneg _)
    (posSemidef_smul_kernel_sub_of_scalar hk₁ hk₂ hpsd_sub)

/-- **Steinwart–Hush–Scovel 1D nested RKHS inclusion on any subset `X : Set ℝ`**:
for `0 < σ₁ ≤ σ₂` and any scalar RKHSs `H₁, H₂` on `X` with kernels `gaussianRBFKernelOn σ₁ X` and
`gaussianRBFKernelOn σ₂ X`, there exists a unique evaluation-preserving continuous linear inclusion
`J : H₂ →L[ℝ] H₁`, and `‖J‖ ≤ √(σ₂ / σ₁)`. -/
theorem existsUnique_clm_gaussianRBFKernelOn_le {X : Set ℝ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂)
    (hk₁ : ∀ x y : X, kernel H₁ x y 1 = gaussianRBFKernelOn σ₁ X x y)
    (hk₂ : ∀ x y : X, kernel H₂ x y 1 = gaussianRBFKernelOn σ₂ X x y) :
    ∃! J : H₂ →L[ℝ] H₁, (∀ ψ x, J ψ x = ψ x) ∧ ‖J‖ ≤ Real.sqrt (σ₂ / σ₁) :=
  existsUnique_clm_gaussianRBFKernel_pullback_le (Subtype.val : X → ℝ) hσ₁ hle hk₁ hk₂

/-- **Steinwart–Hush–Scovel 1D nested RKHS inclusion on `ℝ`**:
for `0 < σ₁ ≤ σ₂` and any scalar RKHSs `H₁, H₂` on `ℝ` with kernels `gaussianRBFKernel σ₁` and
`gaussianRBFKernel σ₂`, there exists a unique evaluation-preserving continuous linear inclusion
`J : H₂ →L[ℝ] H₁`, and `‖J‖ ≤ √(σ₂ / σ₁)`. -/
theorem existsUnique_clm_gaussianRBFKernel_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ ℝ ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ ℝ ℝ]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂)
    (hk₁ : ∀ x y : ℝ, kernel H₁ x y 1 = gaussianRBFKernel σ₁ x y)
    (hk₂ : ∀ x y : ℝ, kernel H₂ x y 1 = gaussianRBFKernel σ₂ x y) :
    ∃! J : H₂ →L[ℝ] H₁, (∀ ψ x, J ψ x = ψ x) ∧ ‖J‖ ≤ Real.sqrt (σ₂ / σ₁) :=
  existsUnique_clm_gaussianRBFKernel_pullback_le id hσ₁ hle hk₁ hk₂

/-- **Multivariate Steinwart–Hush–Scovel nested RKHS inclusion** on any subset (or pullback
`φ : Y → V`) of a finite-dimensional real inner-product space `V` of rank `d = Module.finrank ℝ V`:
for `0 < σ₁ ≤ σ₂`, there exists a unique evaluation-preserving continuous linear inclusion
`J : H₂ →L[ℝ] H₁` with `‖J‖ ≤ √((σ₂ / σ₁) ^ d)`. -/
theorem existsUnique_clm_gaussianRBFKernel_finrank_le {V Y H₁ H₂ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Y ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Y ℝ]
    (φ : Y → V) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂)
    (hk₁ : ∀ x y : Y, kernel H₁ x y 1 = gaussianRBFKernel σ₁ (φ x) (φ y))
    (hk₂ : ∀ x y : Y, kernel H₂ x y 1 = gaussianRBFKernel σ₂ (φ x) (φ y)) :
    ∃! J : H₂ →L[ℝ] H₁, (∀ ψ y, J ψ y = ψ y) ∧
      ‖J‖ ≤ Real.sqrt ((σ₂ / σ₁) ^ Module.finrank ℝ V) := by
  have hpsd_sub : Matrix.PosSemidef fun x y : Y ↦
      (Real.sqrt ((σ₂ / σ₁) ^ Module.finrank ℝ V)) ^ 2 * gaussianRBFKernel σ₁ (φ x) (φ y) -
        gaussianRBFKernel σ₂ (φ x) (φ y) := by
    rw [Real.sq_sqrt (pow_nonneg (div_nonneg (hσ₁.le.trans hle) hσ₁.le) _)]
    exact (posSemidef_pow_div_smul_gaussianRBFKernel_sub_finrank hσ₁ hle).submatrix φ
  exact existsUnique_clm_coe_eq_and_norm_le_of_posSemidef (Real.sqrt_nonneg _)
    (posSemidef_smul_kernel_sub_of_scalar hk₁ hk₂ hpsd_sub)

end BandwidthMonotonicity

/-! ### 4. Sharpness, Critical Bandwidth Threshold, and Strict-Inclusion Witnesses -/

section SharpnessWitnesses

/-- The first Steinwart–Hush–Scovel feature `Φ_{σ, 1}` vanishes at the origin:
`gaussianRBFFeature σ 1 0 = 0`. -/
@[grind =]
theorem gaussianRBFFeature_one_zero (σ : ℝ) : gaussianRBFFeature σ 1 0 = 0 := by
  simp [gaussianRBFFeature_apply]

/-- For `σ ≠ 0`, the first Steinwart–Hush–Scovel feature `Φ_{σ, 1}` is nonzero at `x = 1`. -/
theorem gaussianRBFFeature_one_one_ne_zero {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianRBFFeature σ 1 1 ≠ 0 := by
  rw [gaussianRBFFeature_apply]
  simp only [one_pow, mul_one, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one, pow_one]
  exact mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hσ)

/-- Any `ℓ²(ℕ, ℝ)` vector `c` is represented in any real scalar RKHS `H` on `ℝ` with kernel
`gaussianRBFKernel σ` as `x ↦ ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ` with `‖ψ‖ ≤ ‖c‖`. -/
theorem exists_coe_eq_inner_gaussianRBFFeatureVec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∃ ψ : H, (∀ x : ℝ, ψ x = ⟪c, gaussianRBFFeatureVec σ x⟫_ℝ) ∧ ‖ψ‖ ≤ ‖c‖ := by
  have hker_eq : kernel H = kernel (GaussianFeatureSpace σ) := by
    refine (kernel_eq_positiveDefiniteKernelOperator_of_apply_one hker).trans ?_
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [kernel_gaussianFeatureSpace_eq, TauCeti.positiveDefiniteKernelOperator_apply,
      ContinuousLinearMap.mul_apply']
  let U : GaussianFeatureSpace σ ≃ₗᵢ[ℝ] H :=
    equiv (H := GaussianFeatureSpace σ) (H' := H) hker_eq.symm
  let q : GaussianFeatureSpace σ := Submodule.Quotient.mk c
  exact ⟨U q, fun x ↦ (congrFun (coe_equiv hker_eq.symm q) x).trans
    (gaussianFeatureSpace_mk_apply σ c x),
    (U.norm_map q).trans_le (Submodule.Quotient.norm_mk_le _ _)⟩

/-- Every individual Steinwart–Hush–Scovel feature `gaussianRBFFeature σ n` belongs to any real
scalar RKHS `H` on `ℝ` with kernel `gaussianRBFKernel σ`, with norm bounded by `1`. -/
theorem gaussianRBFFeature_mem_rkhs {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y) (n : ℕ) :
    ∃ ψ : H, (∀ x : ℝ, ψ x = gaussianRBFFeature σ n x) ∧ ‖ψ‖ ≤ 1 := by
  let e_n : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
  obtain ⟨ψ, hψ, hnorm⟩ := exists_coe_eq_inner_gaussianRBFFeatureVec hker e_n
  refine ⟨ψ, fun x ↦ ?_, hnorm.trans_eq (by simp [e_n, lp.norm_single])⟩
  rw [hψ x, lp.inner_eq_tsum, tsum_eq_single n]
  · simp [e_n, lp.single_apply]
  · intro m hm; simp [e_n, lp.single_apply, hm]

/-- Specialized witness for `n = 1`: `gaussianRBFFeature σ 1` is represented by a nonzero element
of `H` vanishing at `0` whenever `σ ≠ 0`. -/
theorem gaussianRBFFeature_one_mem_rkhs {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hσ : σ ≠ 0) (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y) :
    ∃ ψ : H, ψ ≠ 0 ∧ ψ 0 = 0 ∧ ∀ x : ℝ, ψ x = gaussianRBFFeature σ 1 x := by
  obtain ⟨ψ, hψ, _⟩ := gaussianRBFFeature_mem_rkhs hker 1
  refine ⟨ψ, ?_, by rw [hψ 0, gaussianRBFFeature_one_zero], hψ⟩
  intro h0
  have h1 : ψ 1 = 0 := by rw [h0]; simp
  rw [hψ 1] at h1
  exact gaussianRBFFeature_one_one_ne_zero hσ h1

/-- **Sharpness of `(interior X).Nonempty` in isometric restriction**: for `X = ({0} : Set ℝ)`
(which has empty interior) and `σ ≠ 0`, the restriction map `pullbackCLM H (Subtype.val : X → ℝ)`
on any scalar RKHS `H` on `ℝ` with kernel `gaussianRBFKernel σ` is NOT injective
(`pullbackKer H (Subtype.val : ({0} : Set ℝ) → ℝ) ≠ ⊥`). -/
theorem not_injective_restrict_singleton_zero_gaussianRBF {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {σ : ℝ} (hσ : σ ≠ 0) (hker : ∀ x y : ℝ, kernel H x y 1 = gaussianRBFKernel σ x y) :
    ¬ Function.Injective (pullbackCLM H (Subtype.val : ({0} : Set ℝ) → ℝ)) ∧
      pullbackKer H (Subtype.val : ({0} : Set ℝ) → ℝ) ≠ ⊥ := by
  obtain ⟨ψ, hψ_ne, hψ0, _⟩ := gaussianRBFFeature_one_mem_rkhs hσ hker
  have hmem : ψ ∈ pullbackKer H (Subtype.val : ({0} : Set ℝ) → ℝ) := by
    rw [mem_pullbackKer_iff]
    intro z
    have hz : (z : ℝ) = 0 := Set.mem_singleton_iff.mp z.2
    rw [hz]
    exact hψ0
  have hker0 : pullbackCLM H (Subtype.val : ({0} : Set ℝ) → ℝ) ψ = 0 := by
    rw [pullbackKer_def, LinearMap.mem_ker] at hmem
    exact hmem
  refine ⟨fun hinj ↦ hψ_ne (hinj (hker0.trans (map_zero _).symm)), fun hbot ↦ ?_⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hψ_ne hmem

private lemma centralBinom_cast_mul_sq_factorial (k : ℕ) :
    (k.centralBinom : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
  rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast (by simpa [sq, mul_assoc] using h :
    k.centralBinom * k.factorial ^ 2 = (2 * k).factorial)

/-- **Exact critical-bandwidth membership equivalence for centered Gaussian sections**:
for `0 < σ₁`, `0 < σ₂`, and any real scalar RKHS `H₂` on `ℝ` with kernel `gaussianRBFKernel σ₂`,
the centered Gaussian section `x ↦ gaussianRBFKernel σ₁ x 0 = exp(-x² / σ₁²)` belongs to `H₂`
if and only if `σ₂ < √2 * σ₁` (equivalently `σ₂ ^ 2 < 2 * σ₁ ^ 2`). -/
theorem exists_coe_eq_gaussianRBFKernel_center_zero_iff {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ ℝ ℝ]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hk₂ : ∀ x y : ℝ, kernel H₂ x y 1 = gaussianRBFKernel σ₂ x y) :
    (∃ ψ : H₂, ∀ x : ℝ, ψ x = gaussianRBFKernel σ₁ x 0) ↔ σ₂ < Real.sqrt 2 * σ₁ := by
  set δ : ℝ := 1 / σ₂ ^ 2 - 1 / σ₁ ^ 2
  set q : ℝ := (σ₂ ^ 2 * δ / 2) ^ 2
  have hq_nonneg : 0 ≤ q := sq_nonneg _
  have hq_iff : q < 1 / 4 ↔ σ₂ < Real.sqrt 2 * σ₁ := by
    have hprod : σ₂ ^ 2 * δ = 1 - σ₂ ^ 2 / σ₁ ^ 2 := by dsimp [δ]; field_simp [hσ₂.ne', hσ₁.ne']
    have hq_eq : q = (1 - σ₂ ^ 2 / σ₁ ^ 2) ^ 2 / 4 := by dsimp [q]; rw [hprod]; ring
    rw [hq_eq]
    have h4 : (1 - σ₂ ^ 2 / σ₁ ^ 2) ^ 2 / 4 < 1 / 4 ↔ (σ₂ ^ 2 / σ₁ ^ 2 - 1) ^ 2 < 1 ^ 2 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [h4, sq_lt_sq, abs_one, abs_lt]
    have hpos_div : 0 < σ₂ ^ 2 / σ₁ ^ 2 := by positivity
    have hlt2 : (-1 < σ₂ ^ 2 / σ₁ ^ 2 - 1 ∧ σ₂ ^ 2 / σ₁ ^ 2 - 1 < 1) ↔
        σ₂ ^ 2 < 2 * σ₁ ^ 2 :=
      ⟨fun ⟨_, h2⟩ ↦ (div_lt_iff₀ (sq_pos_of_pos hσ₁)).mp (by linarith),
        fun h2 ↦ have h2' := (div_lt_iff₀ (sq_pos_of_pos hσ₁)).mpr h2; ⟨by linarith, by linarith⟩⟩
    rw [hlt2, show 2 * σ₁ ^ 2 = (Real.sqrt 2 * σ₁) ^ 2 by rw [mul_pow, Real.sq_sqrt two_pos.le]]
    exact sq_lt_sq₀ hσ₂.le (by positivity)
  let b : ℕ → ℝ := fun n ↦ if Even n then δ ^ (n / 2) / ((n / 2).factorial : ℝ) else 0
  have hinj_two : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ h ↦
    Nat.mul_left_cancel two_pos h
  have hb_hasSum (x : ℝ) : HasSum (fun n : ℕ ↦ b n * x ^ n) (Real.exp (δ * x ^ 2)) := by
    refine (Function.Injective.hasSum_iff hinj_two (f := fun n ↦ b n * x ^ n) ?_).mp
      ((hasSum_exp_div_factorial (δ * x ^ 2)).congr_fun fun k ↦ ?_)
    · intro n hn
      have hne : ¬ Even n := by
        rintro ⟨k, rfl⟩
        exact hn ⟨k, by ring⟩
      simp [b, hne]
    · dsimp [b]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd (even_two_mul k) hne,
        show 2 * k / 2 = k by omega, mul_pow, ← pow_mul, mul_comm 2 k]; ring
  let cseq : ℕ → ℝ := fun n ↦ b n * (Real.sqrt (n.factorial : ℝ) / (Real.sqrt 2 / σ₂) ^ n)
  have hcseq_mul (n : ℕ) :
      cseq n * ((Real.sqrt 2 / σ₂) ^ n / Real.sqrt (n.factorial : ℝ)) = b n := by
    dsimp [cseq]
    have hnum : (Real.sqrt 2 / σ₂) ^ n ≠ 0 :=
      pow_ne_zero n (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hσ₂.ne')
    have hden : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    field_simp [hnum, hden]
  have hcseq_even_sq (k : ℕ) : (cseq (2 * k)) ^ 2 = (k.centralBinom : ℝ) * q ^ k := by
    dsimp [cseq, b]
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd (even_two_mul k) hne, show 2 * k / 2 = k by omega]
    have hpow2 : ((Real.sqrt 2 / σ₂) ^ (2 * k)) ^ 2 = (2 / σ₂ ^ 2) ^ (2 * k) := by
      rw [← pow_mul, mul_comm (2 * k) 2, pow_mul, div_pow, Real.sq_sqrt two_pos.le]
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hpow2,
      ← centralBinom_cast_mul_sq_factorial k]
    have hfac : (k.factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hinv : 1 / (2 / σ₂ ^ 2) ^ (2 * k) = ((σ₂ ^ 2 / 2) ^ 2) ^ k := by
      rw [one_div, ← inv_pow, inv_div, pow_mul]
    calc (δ ^ k) ^ 2 / (k.factorial : ℝ) ^ 2 *
          (((k.centralBinom : ℝ) * (k.factorial : ℝ) ^ 2) / (2 / σ₂ ^ 2) ^ (2 * k))
        = (k.centralBinom : ℝ) * ((δ ^ 2) ^ k * (1 / (2 / σ₂ ^ 2) ^ (2 * k))) := by
          rw [← pow_mul, mul_comm k 2, pow_mul]
          field_simp [hfac]
      _ = (k.centralBinom : ℝ) * ((δ ^ 2) ^ k * ((σ₂ ^ 2 / 2) ^ 2) ^ k) := by rw [hinv]
      _ = (k.centralBinom : ℝ) * q ^ k := by
          rw [← mul_pow]
          congr 2
          dsimp [q]
          ring
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨⟨c, _, hc_eval⟩, _⟩ :=
      exists_lp_rep_and_analyticOnNhd_of_rkhs_gaussianRBFKernel hk₂ ψ
    let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, gaussianRBFSeriesCoeff σ₂ c n * x ^ n
    have hS_eq (x : ℝ) : S x = Real.exp (δ * x ^ 2) := by
      have h1 := (hψ x).symm.trans (hc_eval x)
      rw [inner_gaussianRBFFeatureVec_eq_exp_mul_tsum] at h1
      have h1' : gaussianRBFKernel σ₁ x 0 = Real.exp (-x ^ 2 / σ₂ ^ 2) * S x := by
        simpa [S, gaussianRBFSeriesCoeff_apply] using h1
      have hmul := congrArg (fun t ↦ Real.exp (x ^ 2 / σ₂ ^ 2) * t) h1'
      rw [← mul_assoc, ← Real.exp_add, show x ^ 2 / σ₂ ^ 2 + -x ^ 2 / σ₂ ^ 2 = 0 by ring,
        Real.exp_zero, one_mul, gaussianRBFKernel_apply, sub_zero, Real.norm_eq_abs, sq_abs,
        ← Real.exp_add] at hmul
      rw [← hmul]; congr 1; dsimp [δ]; ring
    have hb_ps : HasFPowerSeriesAt S (FormalMultilinearSeries.ofScalars ℝ b) 0 :=
      hasFPowerSeriesAt_iff.mpr <| Eventually.of_forall fun x ↦ by
        rw [zero_add, hS_eq x]
        simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hb_hasSum x
    have hp_eq := (hasFPowerSeriesOnBall_gaussianRBFSeries σ₂
      c).hasFPowerSeriesAt.eq_formalMultilinearSeries hb_ps
    have hcoeff_eq : gaussianRBFSeriesCoeff σ₂ c = b :=
      (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ _).mp hp_eq
    have hc_eq (n : ℕ) : c n = cseq n := by
      have hn := congrFun hcoeff_eq n
      rw [gaussianRBFSeriesCoeff_apply, ← hcseq_mul n] at hn
      exact mul_right_cancel₀ (div_ne_zero
        (pow_ne_zero n (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hσ₂.ne'))
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))) hn
    have hsum_even : Summable (fun k : ℕ ↦ (c (2 * k)) ^ 2) :=
      (summable_lp_sq c).comp_injective hinj_two
    have hsum_cb : Summable (fun k : ℕ ↦ (k.centralBinom : ℝ) * q ^ k) :=
      hsum_even.congr fun k ↦ by
        change (c (2 * k)) ^ 2 = (k.centralBinom : ℝ) * q ^ k
        rw [hc_eq (2 * k), hcseq_even_sq k]
    have hq_lt : |q| < 1 / 4 := TauCeti.summable_centralBinom_mul_pow_iff.mp hsum_cb
    rwa [abs_of_nonneg hq_nonneg, hq_iff] at hq_lt
  · intro hlt_crit
    have hsum_cb : Summable (fun k : ℕ ↦ (k.centralBinom : ℝ) * q ^ k) :=
      TauCeti.summable_centralBinom_mul_pow_iff.mpr
        (by rw [abs_of_nonneg hq_nonneg]; exact hq_iff.mpr hlt_crit)
    have hsum_cseq : Summable (fun n : ℕ ↦ (cseq n) ^ 2) := by
      refine (Function.Injective.summable_iff hinj_two (f := fun n ↦ (cseq n) ^ 2) ?_).mp
        (hsum_cb.congr fun k ↦ (hcseq_even_sq k).symm)
      intro n hn
      have hne : ¬ Even n := by
        rintro ⟨k, rfl⟩
        exact hn ⟨k, by ring⟩
      simp [cseq, b, hne]
    let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨cseq, (memℓp_gen_iff (by norm_num)).mpr <|
      hsum_cseq.congr fun n ↦ by
        change (cseq n) ^ 2 = ‖cseq n‖ ^ (2 : ℝ)
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩
    obtain ⟨ψ, hψ_eval, _⟩ := exists_coe_eq_inner_gaussianRBFFeatureVec hk₂ c
    refine ⟨ψ, fun x ↦ ?_⟩
    rw [hψ_eval x, inner_gaussianRBFFeatureVec_eq_exp_mul_tsum]
    have hcongr_n (n : ℕ) :
        c n * ((Real.sqrt 2 / σ₂) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n = b n * x ^ n := by
      change cseq n * ((Real.sqrt 2 / σ₂) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n = b n * x ^ n
      rw [hcseq_mul n]
    have htsum : (∑' n : ℕ, c n * ((Real.sqrt 2 / σ₂) ^ n / Real.sqrt (n.factorial : ℝ)) * x ^ n) =
        Real.exp (δ * x ^ 2) :=
      ((hb_hasSum x).congr_fun hcongr_n).tsum_eq
    rw [htsum, ← Real.exp_add, gaussianRBFKernel_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    congr 1; dsimp [δ]; ring

/-- **Strictness of nested Gaussian RKHS inclusion (`0 < σ₁ < σ₂`)**: for every `0 < σ₁ < σ₂` and
any scalar RKHSs `H₁, H₂` on `ℝ` with kernels `gaussianRBFKernel σ₁` and `gaussianRBFKernel σ₂`,
there exists `ψ₁ : H₁` (explicitly built from the Gaussian section of bandwidth `σ₂ / √2`) which is
NOT represented by any element of `H₂`. -/
theorem exists_strict_inclusion_witness_gaussianRBFKernel_of_lt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ ℝ ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ ℝ ℝ]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hlt : σ₁ < σ₂)
    (hk₁ : ∀ x y : ℝ, kernel H₁ x y 1 = gaussianRBFKernel σ₁ x y)
    (hk₂ : ∀ x y : ℝ, kernel H₂ x y 1 = gaussianRBFKernel σ₂ x y) :
    ∃ ψ₁ : H₁, ¬ ∃ ψ₂ : H₂, ⇑ψ₂ = ⇑ψ₁ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hlt
  set τ : ℝ := σ₂ / Real.sqrt 2
  have hτ_pos : 0 < τ := div_pos hσ₂ (Real.sqrt_pos.mpr two_pos)
  have h_in_H₁ : σ₁ < Real.sqrt 2 * τ := by
    dsimp [τ]; rwa [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  have h_not_in_H₂ : ¬ (σ₂ < Real.sqrt 2 * τ) := by
    dsimp [τ]; rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]; exact lt_irrefl σ₂
  obtain ⟨ψ₁, hψ₁⟩ :=
    (exists_coe_eq_gaussianRBFKernel_center_zero_iff hτ_pos hσ₁ hk₁).mpr h_in_H₁
  exact ⟨ψ₁, fun ⟨ψ₂, hψ₂⟩ ↦ h_not_in_H₂
    ((exists_coe_eq_gaussianRBFKernel_center_zero_iff hτ_pos hσ₂ hk₂).mp
      ⟨ψ₂, fun x ↦ (congrFun hψ₂ x).trans (hψ₁ x)⟩)⟩

/-- **Impossibility of the reverse Loewner bound on `ℝ` (`0 < σ₁ < σ₂`)**: there exists NO scalar
`c ≥ 0` for which `c ^ 2 • gaussianRBFKernel σ₂ - gaussianRBFKernel σ₁` is positive semidefinite
on `ℝ`. -/
theorem not_exists_posSemidef_smul_gaussianRBFKernel_sub_of_lt {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hlt : σ₁ < σ₂) :
    ¬ ∃ c : ℝ, 0 ≤ c ∧
      Matrix.PosSemidef (fun x y : ℝ ↦
        c ^ 2 * gaussianRBFKernel σ₂ x y - gaussianRBFKernel σ₁ x y) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernel (E := ℝ) σ₁)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernel σ₁)⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (gaussianRBFKernel (E := ℝ) σ₂)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianRBFKernel σ₂)⟩
  let H₁ := (posSemidef_gaussianRBFKernel (E := ℝ) σ₁).KolmogorovSpace
  let H₂ := (posSemidef_gaussianRBFKernel (E := ℝ) σ₂).KolmogorovSpace
  have hk₁ : ∀ x y : ℝ, kernel H₁ x y 1 = gaussianRBFKernel σ₁ x y := fun x y ↦ by
    rw [OfKernel.kernel_ofKernel]; simp
  have hk₂ : ∀ x y : ℝ, kernel H₂ x y 1 = gaussianRBFKernel σ₂ x y := fun x y ↦ by
    rw [OfKernel.kernel_ofKernel]; simp
  rintro ⟨c, hc, hpsd⟩
  have hop := posSemidef_smul_kernel_sub_of_scalar hk₂ hk₁ hpsd
  have hall : ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁ :=
    forall_exists_coe_eq_iff_exists_posSemidef.mpr ⟨c, hc, hop⟩
  obtain ⟨ψ₁, hnot⟩ := exists_strict_inclusion_witness_gaussianRBFKernel_of_lt hσ₁ hlt hk₁ hk₂
  exact hnot (hall ψ₁)

end SharpnessWitnesses

end RKHS
