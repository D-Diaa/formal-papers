/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Poisson–Littlewood–Paley Decomposition, `H^s` Plancherel Equivalence, and Spatial Decay

This module develops the one-dimensional **Poisson–Littlewood–Paley decomposition** on `ℝ`,
combining `TauCeti`'s inhomogeneous Littlewood–Paley partition
(`ContDiffBump.inhomogeneousLittlewoodPaley`) and `L²` Fourier multipliers
(`MeasureTheory.Lp.fourierMultiplierCLM`) with the Cauchy–Poisson kernel (`Fourier.poissonKernel`)
and real fractional Sobolev spaces (`PaperLib.RealFracSobolev`).

## Main declarations

* `Fourier.poissonKernel`, `Fourier.poissonKernel_eq_cauchyPDFReal`,
  `Fourier.poissonKernel_eq_im_inv`, `Fourier.fourier_poissonKernel`:
  Cauchy–Poisson kernel `P_η(x) = (η / π) / (x² + η²)`, Cauchy density and resolvent identities,
  and Fourier transform `𝓕 P_η(ξ) = exp (-2π η |ξ|)`.
* `Fourier.poissonSymbol`, `Fourier.poissonConv`, `Fourier.norm_poissonConv_le`,
  `Fourier.poissonConv_comp_poissonConv`, `Fourier.poissonConv_ae_eq_integral`:
  `L²` Poisson multiplier, contraction bound, semigroup law `P_{η₁} ∘ P_{η₂} = P_{η₁ + η₂}`,
  and a.e. convolution integral representation.
* `Fourier.lpSchwartzSymbol`, `Fourier.lpSymbol`, `Fourier.lpBlock`, `Fourier.poissonLPSymbol`,
  `Fourier.poissonLPBlock`, `Fourier.poissonConv_poissonLPBlock`,
  `Fourier.tendsto_sum_poissonConv_poissonLPBlock`:
  dyadic Littlewood–Paley blocks `Δ_j`, Poisson-unsmoothed blocks `g_j`, exact factorization
  `P_{2^{-j}} * g_j(f) = Δ_j f`, and `L²` reconstruction `∑_{j ≤ N} P_{2^{-j}} * g_j(f) → f`.
* `Fourier.exists_norm_sq_realFracSobolev_equiv_poissonLP`,
  `Fourier.poissonLPPartialSum`, `Fourier.toLp_poissonLPPartialSum_complex`,
  `Fourier.tendsto_poissonLPPartialSum`:
  two-sided `H^s` Plancherel norm equivalence (`s ≥ 0`) for `RealFracSobolev ℝ s` in terms of
  `∑' j : ℕ, 2 ^ (2 * s * j) * ‖poissonLPBlock φ j u_ℂ‖ ^ 2`, together with genuine `H^s` norm
  convergence `poissonLPPartialSum φ n u → u` in `RealFracSobolev ℝ s`.
* `Fourier.lpKernel`, `Fourier.poissonLPSchwartzSymbolSucc`, `Fourier.poissonLPKernel`,
  `Fourier.lpKernel_succ_apply`, `Fourier.poissonLPKernel_apply_eq_rescale`,
  `Fourier.lpBlock_ae_eq_integral`, `Fourier.poissonLPBlock_succ_ae_eq_integral`,
  `Fourier.exists_norm_lpKernel_conv_le`, `Fourier.exists_norm_poissonLPKernel_conv_le`:
  Schwartz convolution kernels, exact dyadic rescaling, and arbitrary real-order (`M ≥ 0`)
  off-support spatial decay for functions vanishing a.e. outside `[-R, R]`.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric ProbabilityTheory Set TauCeti
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal
  Real SchwartzMap Topology

namespace Fourier

private lemma l2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 (volume : Measure ℝ)) : ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-! ### 1. Cauchy–Poisson Kernel Identities, Fourier Transform, and `L²` Semigroup -/

section PoissonKernel

/-- The one-dimensional Cauchy–Poisson kernel `P_η(t) = (η / π) / (t² + η²)`. -/
@[expose] def poissonKernel (η t : ℝ) : ℝ := (η / π) / (t ^ 2 + η ^ 2)

/-- Definitional unfolding of `Fourier.poissonKernel`. -/
theorem poissonKernel_def (η t : ℝ) : poissonKernel η t = (η / π) / (t ^ 2 + η ^ 2) := rfl

/-- The Cauchy–Poisson kernel is nonnegative for `η ≥ 0`. -/
theorem poissonKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : 0 ≤ poissonKernel η t := by
  rw [poissonKernel_def]; positivity

/-- For `η > 0`, `Fourier.poissonKernel η x` coincides with the centered Cauchy density
`cauchyPDFReal 0 ⟨η, η.le⟩ x`. -/
theorem poissonKernel_eq_cauchyPDFReal {η : ℝ} (hη : 0 < η) (x : ℝ) :
    poissonKernel η x = cauchyPDFReal 0 (NNReal.mk η hη.le) x := by
  rw [poissonKernel_def, cauchyPDFReal_def]
  simp only [NNReal.coe_mk, sub_zero]
  ring

/-- For `η > 0`, `Fourier.poissonKernel η` is Lebesgue integrable on `ℝ`. -/
theorem integrable_poissonKernel {η : ℝ} (hη : 0 < η) :
    Integrable (poissonKernel η) volume := by
  have heq : poissonKernel η = cauchyPDFReal 0 (NNReal.mk η hη.le) :=
    funext (poissonKernel_eq_cauchyPDFReal hη)
  rw [heq]
  exact integrable_cauchyPDFReal 0

/-- Resolvent representation of the Cauchy–Poisson kernel:
`poissonKernel η x = π⁻¹ * Im ((x - I * η)⁻¹)`. -/
theorem poissonKernel_eq_im_inv (η x : ℝ) :
    poissonKernel η x = π⁻¹ * (((x : ℂ) - Complex.I * (η : ℂ))⁻¹).im := by
  rw [poissonKernel_def, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, one_mul, zero_sub, neg_neg, sq]
  ring

/-- The Fourier transform of `poissonKernel η` (`η > 0`) under Mathlib's convention
`𝓕 f ξ = ∫ x, exp (-2π i x ξ) f x` is `exp (-2π η |ξ|)`. -/
theorem fourier_poissonKernel {η : ℝ} (hη : 0 < η) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (poissonKernel η x : ℂ)) ξ = (Real.exp (-(2 * π * η * |ξ|)) : ℂ) := by
  have hγ : NNReal.mk η hη.le ≠ 0 := fun h ↦ hη.ne' (congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h)
  have h1 := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ (-(2 * π * ξ))
  have habs : η * |-(2 * π * ξ)| = 2 * π * η * |ξ| := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; ring
  rw [NNReal.coe_mk, habs] at h1
  rw [Real.fourier_eq', ← h1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [poissonKernel_eq_cauchyPDFReal hη x]
  change Complex.exp (↑(-2 * π * (inner ℝ x ξ : ℝ)) * Complex.I) •
    (cauchyPDFReal 0 (NNReal.mk η hη.le) x : ℂ) = _
  rw [smul_eq_mul]; congr 2
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma memLp_poissonSymbol_fun (η : ℝ) :
    MemLp (fun ξ : ℝ ↦ (Real.exp (-(2 * π * max 0 η * |ξ|)) : ℂ)) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg))).aestronglyMeasurable
    1 (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hnn : 0 ≤ max 0 η := le_max_left _ _
  linarith [show (0 : ℝ) ≤ 2 * π * max 0 η * |ξ| by positivity]

/-- The bounded Fourier symbol `ξ ↦ exp (-2π η |ξ|)` (for `η ≥ 0`; clamped at `0` for `η < 0`)
of the Poisson kernel `P_η` as an element of `L^∞(ℝ, ℂ)`. -/
def poissonSymbol (η : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_poissonSymbol_fun η).toLp _

/-- Almost-everywhere evaluation of `poissonSymbol η` for `0 ≤ η`. -/
theorem poissonSymbol_ae {η : ℝ} (hη : 0 ≤ η) :
    poissonSymbol η =ᵐ[volume] fun ξ : ℝ ↦ (Real.exp (-(2 * π * η * |ξ|)) : ℂ) := by
  unfold poissonSymbol
  filter_upwards [(memLp_poissonSymbol_fun η).coeFn_toLp] with ξ hξ
  rw [hξ, max_eq_right hη]

/-- The `L²` Poisson convolution operator `f ↦ P_η * f`, defined as the `L²` Fourier multiplier
with symbol `ξ ↦ exp (-2π η |ξ|)`. -/
@[expose] def poissonConv (η : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (poissonSymbol η)

/-- Definitional unfolding of `Fourier.poissonConv`. -/
theorem poissonConv_def (η : ℝ) :
    poissonConv η = Lp.fourierMultiplierCLM ℂ (poissonSymbol η) := rfl

/-- Semigroup property of the `L²` Poisson operators: `P_{η₁} ∘ P_{η₂} = P_{η₁ + η₂}` for
`η₁, η₂ ≥ 0`. -/
theorem poissonConv_comp_poissonConv {η₁ η₂ : ℝ} (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂) :
    (poissonConv η₁).comp (poissonConv η₂) = poissonConv (η₁ + η₂) := by
  rw [poissonConv_def, poissonConv_def, poissonConv_def,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (poissonSymbol η₁) (poissonSymbol η₂),
    poissonSymbol_ae h₁, poissonSymbol_ae h₂, poissonSymbol_ae (add_nonneg h₁ h₂)]
    with ξ hm h1 h2 h12
  rw [hm]
  change (poissonSymbol η₁ : ℝ → ℂ) ξ • (poissonSymbol η₂ : ℝ → ℂ) ξ = _
  rw [h1, h2, h12, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

/-- The Poisson operator `P_η` is a contraction on `L²(ℝ, ℂ)` for `η ≥ 0`. -/
theorem norm_poissonConv_le {η : ℝ} (hη : 0 ≤ η) : ‖poissonConv η‖ ≤ 1 := by
  rw [poissonConv_def]
  refine (Lp.norm_fourierMultiplierCLM_le (E := ℝ) (F := ℂ) (poissonSymbol η)).trans ?_
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [poissonSymbol_ae hη] with ξ hξ
  rw [hξ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  linarith [show (0 : ℝ) ≤ 2 * π * η * |ξ| by positivity]

private lemma poissonKernel_le_inv_pi_mul {η : ℝ} (hη : 0 < η) (t : ℝ) :
    poissonKernel η t ≤ (π * η)⁻¹ := by
  rw [poissonKernel_def]
  calc (η / π) / (t ^ 2 + η ^ 2) ≤ (η / π) / η ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg t])
    _ = (π * η)⁻¹ := by field_simp [Real.pi_ne_zero, hη.ne']

private lemma memLp_two_of_integrable_of_bound {g : ℝ → ℂ} {M : ℝ}
    (hint : Integrable g volume) (hbd : ∀ x : ℝ, ‖g x‖ ≤ M) :
    MemLp g 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul M).mono' (hint.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

private lemma memLp_poissonKernel_two {η : ℝ} (hη : 0 < η) :
    MemLp (fun t : ℝ ↦ (poissonKernel η t : ℂ)) 2 (volume : Measure ℝ) :=
  memLp_two_of_integrable_of_bound (M := (π * η)⁻¹) (integrable_poissonKernel hη).ofReal fun t ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hη.le t)]
    exact poissonKernel_le_inv_pi_mul hη t

/-- On `L²(ℝ, ℂ)`, `poissonConv η f` agrees almost everywhere with the concrete convolution integral
`x ↦ ∫ y, poissonKernel η (x - y) * f y`. -/
theorem poissonConv_ae_eq_integral {η : ℝ} (hη : 0 < η) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonConv η f =ᵐ[volume] fun x : ℝ ↦ ∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * f y := by
  have hK1 : Integrable (fun t : ℝ ↦ (poissonKernel η t : ℂ)) volume :=
    (integrable_poissonKernel hη).ofReal
  have hKx : ∀ x : ℝ, MemLp (fun y : ℝ ↦ (poissonKernel η (x - y) : ℂ)) 2 volume := fun x ↦
    (memLp_poissonKernel_two hη).comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hschwartz : ∀ u : 𝓢(ℝ, ℂ),
      poissonConv η (u.toLp 2) =ᵐ[volume]
        fun x : ℝ ↦ ∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * u y := fun u ↦ by
    set conv_u : ℝ → ℂ :=
      (fun t : ℝ ↦ (poissonKernel η t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (u : ℝ → ℂ)
    have hconv_eq : ∀ x : ℝ, conv_u x = ∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * u y := fun x ↦ by
      change ∫ t : ℝ, (poissonKernel η t : ℂ) * u (x - t) = _
      simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ ↦ (poissonKernel η (x - y) : ℂ) * u y) (volume : Measure ℝ) x
    have hconv_int : Integrable conv_u volume :=
      hK1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) u.integrable
    have hconv_F : ∀ ξ : ℝ, 𝓕 conv_u ξ =
        (Real.exp (-(2 * π * η * |ξ|)) : ℂ) * 𝓕 (u : ℝ → ℂ) ξ := fun ξ ↦ by
      dsimp only [conv_u]
      rw [Real.fourier_mul_convolution_eq hK1 u.integrable ξ, fourier_poissonKernel hη ξ]
    have hconv_mem2 : MemLp conv_u 2 volume := by
      refine memLp_two_of_integrable_of_bound (M := (π * η)⁻¹ * ∫ y : ℝ, ‖u y‖) hconv_int fun x ↦ ?_
      rw [hconv_eq x]
      calc ‖∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * u y‖
          ≤ ∫ y : ℝ, ‖(poissonKernel η (x - y) : ℂ) * u y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, (π * η)⁻¹ * ‖u y‖ :=
            integral_mono ((hKx x).integrable_mul (u.memLp 2 volume)).norm
              (u.integrable.norm.const_mul _) fun y ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hη.le _)]
                exact mul_le_mul_of_nonneg_right (poissonKernel_le_inv_pi_mul hη _) (norm_nonneg _)
        _ = (π * η)⁻¹ * ∫ y : ℝ, ‖u y‖ := integral_const_mul _ _
    have hLp_eq : poissonConv η (u.toLp 2) = hconv_mem2.toLp conv_u := by
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      change 𝓕 (poissonConv η (u.toLp 2)) = 𝓕 (hconv_mem2.toLp conv_u)
      rw [poissonConv_def, Lp.fourier_fourierMultiplierCLM]
      apply Lp.ext
      have hFu : (𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 (u : ℝ → ℂ) := by
        simpa [SchwartzMap.toLp] using u.integrable.coeFn_fourier_toLp (u.memLp 2 volume)
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (poissonSymbol η) (𝓕 (u.toLp 2)),
        poissonSymbol_ae hη.le, hconv_int.coeFn_fourier_toLp hconv_mem2, hFu]
        with ξ hsmul hsym h1 h2
      rw [hsmul]
      change (poissonSymbol η : ℝ → ℂ) ξ • (𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
      rw [hsym, h1, h2, hconv_F ξ, smul_eq_mul]
    filter_upwards [hLp_eq ▸ hconv_mem2.coeFn_toLp] with x hx
    rw [hx, hconv_eq x]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(ℝ, ℂ), Tendsto (fun n ↦ (u n).toLp 2) atTop (𝓝 f) := by
    have := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    exact ⟨u, by convert hvf using 2 with n; exact hu n⟩
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((poissonConv η).continuous.tendsto f).comp hu)).exists_seq_tendsto_ae
  have hsch : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ,
      poissonConv η ((u n).toLp 2) x =
        ∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * ((u n).toLp 2 : ℝ → ℂ) y :=
    ae_all_iff.2 fun n ↦ by
      filter_upwards [hschwartz (u n)] with x hx
      rw [hx]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (u n) 2] with y hy; rw [hy]
  filter_upwards [hae, hsch] with x hx hxs
  refine tendsto_nhds_unique hx ?_
  have hpair : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2 ((hKx x).toLp _) g =
        ∫ y : ℝ, (poissonKernel η (x - y) : ℂ) * g y := fun g ↦ by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hKx x).coeFn_toLp] with y hy
    rw [ContinuousLinearMap.lsmul_apply, hy, smul_eq_mul]
  simp only [Function.comp_apply, hxs, ← hpair]
  exact ((((ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2
    ((hKx x).toLp _)).continuous.tendsto f).comp hu).comp hns.tendsto_atTop

end PoissonKernel

/-! ### 2. Dyadic Littlewood–Paley and Poisson-Unsmoothed Blocks -/

section PoissonLPBlocks

variable (φ : ContDiffBump (0 : ℝ))

/-- The `j`-th inhomogeneous Littlewood–Paley symbol `ψ_j` as a complex Schwartz function on `ℝ`. -/
def lpSchwartzSymbol (j : ℕ) : 𝓢(ℝ, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

/-- Pointwise evaluation of `Fourier.lpSchwartzSymbol`. -/
@[simp] theorem lpSchwartzSymbol_apply (j : ℕ) (ξ : ℝ) :
    lpSchwartzSymbol φ j ξ = (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- The `j`-th Littlewood–Paley symbol as an element of `L^∞(ℝ, ℂ)`. -/
@[expose] def lpSymbol (j : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (lpSchwartzSymbol φ j).toLp ∞

/-- The `j`-th dyadic Littlewood–Paley block `Δ_j = T_{ψ_j}` on `L²(ℝ, ℂ)`. -/
@[expose] def lpBlock (j : ℕ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (lpSymbol φ j)

/-- Definitional unfolding of `Fourier.lpBlock`. -/
theorem lpBlock_def (j : ℕ) :
    lpBlock φ j = Lp.fourierMultiplierCLM ℂ (lpSymbol φ j) := rfl

private lemma poissonLPSymbolFun_bound (j : ℕ) (ξ : ℝ) :
    ‖((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)‖ ≤
      Real.exp (2 * π * φ.rOut) := by
  by_cases hξ : 2 ^ j * φ.rOut ≤ |ξ|
  · have hzero : φ.inhomogeneousLittlewoodPaley j ξ = 0 :=
      φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by simpa [Real.norm_eq_abs] using hξ)
    rw [hzero, mul_zero, Complex.ofReal_zero, norm_zero]; exact Real.exp_nonneg _
  · push Not at hξ
    have hexp : Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ≤ Real.exp (2 * π * φ.rOut) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : ((2 : ℝ) ^ j)⁻¹ * |ξ| ≤ φ.rOut := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _)
      (φ.abs_inhomogeneousLittlewoodPaley_le_one j ξ)).trans hexp

private lemma memLp_poissonLPSymbol (j : ℕ) :
    MemLp (fun ξ : ℝ ↦ ((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous)).aestronglyMeasurable
    (Real.exp (2 * π * φ.rOut)) (.of_forall (poissonLPSymbolFun_bound φ j))

/-- The `j`-th Poisson-unsmoothed Littlewood–Paley symbol
`σ_j(ξ) = exp (2π · 2^{-j} |ξ|) · ψ_j(ξ)` as an element of `L^∞(ℝ, ℂ)`. -/
def poissonLPSymbol (j : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_poissonLPSymbol φ j).toLp _

/-- Almost-everywhere evaluation of `Fourier.poissonLPSymbol`. -/
theorem poissonLPSymbol_ae (j : ℕ) :
    poissonLPSymbol φ j =ᵐ[volume] fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) :=
  (memLp_poissonLPSymbol φ j).coeFn_toLp

/-- The `j`-th Poisson-unsmoothed dyadic block `g_j = T_{σ_j}` on `L²(ℝ, ℂ)`. -/
@[expose] def poissonLPBlock (j : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (poissonLPSymbol φ j)

/-- Definitional unfolding of `Fourier.poissonLPBlock`. -/
theorem poissonLPBlock_def (j : ℕ) :
    poissonLPBlock φ j = Lp.fourierMultiplierCLM ℂ (poissonLPSymbol φ j) := rfl

/-- Exact Poisson factorization of every dyadic Littlewood–Paley block:
`P_{2^{-j}} * g_j(f) = Δ_j f`. -/
theorem poissonConv_poissonLPBlock (j : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f) = lpBlock φ j f := by
  change ((poissonConv ((2 : ℝ) ^ j)⁻¹).comp (poissonLPBlock φ j)) f = lpBlock φ j f
  congr 1
  rw [poissonConv_def, poissonLPBlock_def, lpBlock_def,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (poissonSymbol ((2 : ℝ) ^ j)⁻¹) (poissonLPSymbol φ j),
    poissonSymbol_ae (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹),
    poissonLPSymbol_ae φ j, (lpSchwartzSymbol φ j).coeFn_toLp ∞] with ξ hm hP hσ hψ
  rw [hm]
  change (poissonSymbol ((2 : ℝ) ^ j)⁻¹ : ℝ → ℂ) ξ • (poissonLPSymbol φ j : ℝ → ℂ) ξ = _
  dsimp only [lpSymbol]
  rw [hP, hσ, hψ, lpSchwartzSymbol_apply, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- `L²` reconstruction of any `f ∈ L²(ℝ, ℂ)` as the limit of partial sums of its
Poisson-convolved dyadic blocks:
`∑_{j ≤ N} P_{2^{-j}} * g_j(f) → f` in `L²(ℝ, ℂ)`. -/
theorem tendsto_sum_poissonConv_poissonLPBlock (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
        poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f))
      atTop (𝓝 f) := by
  simp_rw [poissonConv_poissonLPBlock]
  have hcoe : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), lpSymbol φ j :
      Lp ℂ ∞ (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ ((φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ) := fun N ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) fun j ↦ lpSymbol φ j,
      ae_all_iff.2 fun j ↦ (lpSchwartzSymbol φ j).coeFn_toLp ∞ (volume : Measure ℝ)] with ξ h₁ h₂
    rw [h₁]; dsimp only [lpSymbol]
    simp only [h₂, lpSchwartzSymbol_apply, ← Complex.ofReal_sum,
      φ.sum_inhomogeneousLittlewoodPaley_range]
  set oneLp : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℂ)).toLp _
  have honeLp : oneLp =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  have h1 : Lp.fourierMultiplierCLM ℂ oneLp f = f := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) honeLp]; simp
  have h := Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (l := atTop) (C := 1)
    (m := fun N ↦ ∑ j ∈ Finset.range (N + 1), lpSymbol φ j) (m₀ := oneLp)
    (Eventually.of_forall fun N ↦ ?_) ?_ f
  · simpa only [lpBlock_def, Lp.fourierMultiplierCLM_sum, sum_apply, h1] using h
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hcoe N] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one
  · filter_upwards [ae_all_iff.2 hcoe, honeLp] with ξ h₁ h₂
    simp only [h₁, h₂]
    have hsum := (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, φ.sum_inhomogeneousLittlewoodPaley_range] at hsum
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hsum

end PoissonLPBlocks

/-! ### 3. Two-Sided `H^s` Plancherel Equivalence and `H^s` Reconstruction -/

section SobolevEquivalence

variable (φ : ContDiffBump (0 : ℝ))

private lemma norm_sq_poissonLPBlock_eq_integral (j : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖poissonLPBlock φ j f‖ ^ 2 =
      ∫ ξ : ℝ, (Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
          φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq, poissonLPBlock_def, Lp.fourier_fourierMultiplierCLM,
    l2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (poissonLPSymbol φ j) (𝓕 f),
    poissonLPSymbol_ae φ j] with ξ h1 h2
  rw [h1]
  change ‖(poissonLPSymbol φ j : ℝ → ℂ) ξ • (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 = _
  rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma sum_lpSymbol_ae (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), lpSymbol φ j : Lp ℂ ∞ (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) fun j ↦ lpSymbol φ j,
    ae_all_iff.2 fun j ↦ (lpSchwartzSymbol φ j).coeFn_toLp ∞ (volume : Measure ℝ)] with ξ h₁ h₂
  rw [h₁]; dsimp only [lpSymbol]
  simp only [h₂, lpSchwartzSymbol_apply, ← Complex.ofReal_sum,
    φ.sum_inhomogeneousLittlewoodPaley_range]

private lemma fourier_sum_poissonConv_poissonLPBlock_ae (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f)) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) *
        (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  simp_rw [poissonConv_poissonLPBlock, lpBlock_def]
  have hsum : (∑ j ∈ Finset.range (n + 1), Lp.fourierMultiplierCLM ℂ (lpSymbol φ j) f) =
      Lp.fourierMultiplierCLM ℂ (∑ j ∈ Finset.range (n + 1), lpSymbol φ j) f := by
    rw [Lp.fourierMultiplierCLM_sum, sum_apply]
  rw [hsum, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (∑ j ∈ Finset.range (n + 1), lpSymbol φ j) (𝓕 f),
    sum_lpSymbol_ae φ n] with ξ h1 h2
  rw [h1]
  change ((∑ j ∈ Finset.range (n + 1), lpSymbol φ j : Lp ℂ ∞ (volume : Measure ℝ)) : ℝ → ℂ) ξ •
    (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [h2, smul_eq_mul]

private lemma complex_sum_poissonConv_poissonLPBlock_eq_compLp (n : ℕ)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    let vC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp v
    let sC : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j vC)
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp sC) = sC := by
  intro vC sC
  set m : 𝓢(ℝ, ℂ) :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero n (two_ne_zero' ℝ)))).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ n)⁻¹)))
  have hm_apply : ∀ ξ : ℝ, m ξ = ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun _ _
  have hm_sym : ∑ j ∈ Finset.range (n + 1), lpSymbol φ j = m.toLp ∞ := by
    apply Lp.ext
    filter_upwards [sum_lpSymbol_ae φ n, m.coeFn_toLp ∞] with ξ h1 h2
    rw [h1, h2, hm_apply]
  have hsC_eq : sC = Lp.fourierMultiplierCLM ℂ (m.toLp ∞) vC := by
    dsimp only [sC]
    simp_rw [poissonConv_poissonLPBlock, lpBlock_def]
    rw [← sum_apply, ← Lp.fourierMultiplierCLM_sum, hm_sym]
  have hK_real : ∀ t : ℝ, (𝓕⁻ m : 𝓢(ℝ, ℂ)) t = (((𝓕⁻ m : 𝓢(ℝ, ℂ)) t).re : ℂ) := fun t ↦ by
    rw [SchwartzMap.fourierInv_coe]
    refine fourierInv_eq_re_of_map_neg_eq_conj (m : ℝ → ℂ) (fun ξ ↦ ?_) t
    rw [hm_apply, hm_apply, smul_neg, φ.neg, Complex.conj_ofReal]
  have hsC_conv : sC =ᵐ[volume]
      fun x : ℝ ↦ ((∫ y : ℝ, ((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y : ℝ) : ℂ) := by
    rw [hsC_eq]
    filter_upwards [m.coeFn_fourierMultiplierCLM_toLp vC] with x hx
    rw [hx]
    trans ∫ y : ℝ, ((((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y : ℝ) : ℂ)
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with y hy
      rw [smul_eq_mul, hK_real (x - y), hy, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    · exact integral_ofReal (f := fun y : ℝ ↦ ((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y)
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp sC),
    Complex.reCLM.coeFn_compLp sC, hsC_conv] with x h1 h2 h3
  rw [h1, h2, h3, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

/-- The `n`-th partial sum `∑_{j = 0}^n P_{2^{-j}} * g_j(u)` of the Poisson–Littlewood–Paley
decomposition of `u : RealFracSobolev ℝ s`, realized directly as an element of
`RealFracSobolev ℝ s`. -/
def poissonLPPartialSum {s : ℝ} (n : ℕ) (u : RealFracSobolev ℝ s) : RealFracSobolev ℝ s where
  toLp := Complex.reCLM.compLp
    (∑ j ∈ Finset.range (n + 1),
      poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j (Complex.ofRealCLM.compLp u.toLp)))
  mem_sobolev := by
    rw [RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier,
      complex_sum_poissonConv_poissonLPBlock_eq_compLp φ n u.toLp]
    set uC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp u.toLp
    set sC : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j uC)
    have hu_jb : MemLp (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume :=
      (RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier u.toLp).mp u.mem_sobolev
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 sC : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
      (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne')).aestronglyMeasurable
        |>.smul (Lp.aestronglyMeasurable (𝓕 sC))
    refine hu_jb.mono hmeas ?_
    filter_upwards [fourier_sum_poissonConv_poissonLPBlock_ae φ n uC] with ξ hξ
    rw [hξ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ), mul_assoc, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one

/-- Complexifying `(poissonLPPartialSum φ n u).toLp` recovers the complex `L²` partial sum
`∑_{j = 0}^n P_{2^{-j}} * g_j(u_ℂ)`. -/
@[simp] theorem toLp_poissonLPPartialSum_complex {s : ℝ} (n : ℕ) (u : RealFracSobolev ℝ s) :
    Complex.ofRealCLM.compLp (poissonLPPartialSum φ n u).toLp =
      ∑ j ∈ Finset.range (n + 1),
        poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j (Complex.ofRealCLM.compLp u.toLp)) :=
  complex_sum_poissonConv_poissonLPBlock_eq_compLp φ n u.toLp

private lemma realFracSobolev_norm_sq_eq_fourier_integral {s : ℝ} (hs : 0 ≤ s)
    (w : RealFracSobolev ℝ s) :
    let F2 : ℝ → ℝ := fun ξ ↦ ‖(𝓕 (Complex.ofRealCLM.compLp w.toLp) :
      Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2
    Integrable (fun ξ : ℝ ↦ (1 + (2 * π * |ξ|) ^ (2 * s)) * F2 ξ) volume ∧
      ‖w‖ ^ 2 = ∫ ξ : ℝ, (1 + (2 * π * |ξ|) ^ (2 * s)) * F2 ξ := by
  intro F2
  have hwF : w.fourierLp = 𝓕 (Complex.ofRealCLM.compLp w.toLp) := by
    rw [RealFracSobolev.fourierLp_def]
  have hint1 : Integrable (fun ξ : ℝ ↦ (2 * π * |ξ|) ^ (2 * s) * F2 ξ) volume := by
    refine (w.memLp_weightedFourier hs).norm.integrable_sq.congr ?_
    filter_upwards with ξ
    dsimp only [F2]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show s * 2 = 2 * s by ring, Real.norm_eq_abs, hwF]
  have hint2 : Integrable F2 volume :=
    (Lp.memLp (𝓕 (Complex.ofRealCLM.compLp w.toLp))).norm.integrable_sq
  have hint_full : Integrable (fun ξ : ℝ ↦ (1 + (2 * π * |ξ|) ^ (2 * s)) * F2 ξ) volume :=
    (hint2.add hint1).congr (.of_forall fun ξ ↦ by dsimp only [Pi.add_apply, F2]; ring)
  refine ⟨hint_full, ?_⟩
  have h2 : w.fracSeminormSq = ∫ ξ : ℝ, (2 * π * |ξ|) ^ (2 * s) * F2 ξ := by
    rw [w.fracSeminormSq_eq_integral hs, hwF]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp only [F2, Real.norm_eq_abs])
  have h3 : ‖w.toLp‖ ^ 2 = ∫ ξ : ℝ, F2 ξ := by
    have hcomp : ‖Complex.ofRealCLM.compLp w.toLp‖ ^ 2 = ‖w.toLp‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp w.toLp] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    rw [← hcomp, ← Lp.norm_fourier_eq, l2_norm_sq_eq_integral]
  rw [w.norm_sq_eq, h2, h3, ← integral_add hint1 hint2]
  exact integral_congr_ae (.of_forall fun ξ ↦ by ring)

/-- **`H^s` norm convergence of Poisson–Littlewood–Paley partial sums.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)`, smoothness order `s ≥ 0`, and
`u : RealFracSobolev ℝ s`, the partial sums `poissonLPPartialSum φ n u` converge to `u` in the
`RealFracSobolev ℝ s` norm topology as `n → ∞`. -/
theorem tendsto_poissonLPPartialSum {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev ℝ s) :
    Tendsto (fun n : ℕ ↦ poissonLPPartialSum φ n u) atTop (𝓝 u) := by
  set uC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp u.toLp
  let W : ℝ → ℝ := fun ξ ↦ 1 + (2 * π * |ξ|) ^ (2 * s)
  let F2 : ℝ → ℝ := fun ξ ↦ ‖(𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2
  have hW_nn : ∀ ξ : ℝ, 0 ≤ W ξ := fun _ ↦ by dsimp only [W]; positivity
  obtain ⟨hint_full, _⟩ := realFracSobolev_norm_sq_eq_fourier_integral hs u
  change Integrable (fun ξ : ℝ ↦ W ξ * F2 ξ) volume at hint_full
  have hnorm_sub : ∀ n : ℕ, ‖poissonLPPartialSum φ n u - u‖ ^ 2 =
      ∫ ξ : ℝ, (W ξ * F2 ξ) * (1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 := fun n ↦ by
    obtain ⟨_, hsq⟩ := realFracSobolev_norm_sq_eq_fourier_integral hs
      (poissonLPPartialSum φ n u - u)
    rw [hsq]
    have hcomp_sub : Complex.ofRealCLM.compLp (poissonLPPartialSum φ n u - u).toLp =
        Complex.ofRealCLM.compLp (poissonLPPartialSum φ n u).toLp - uC := by
      rw [RealFracSobolev.toLp_sub]
      exact map_sub (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) _ _
    rw [hcomp_sub, toLp_poissonLPPartialSum_complex]
    set sC := ∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j uC)
    have hF_sub : 𝓕 (sC - uC) = (𝓕 sC : Lp ℂ 2 (volume : Measure ℝ)) - 𝓕 uC :=
      map_sub (Lp.fourierTransformₗᵢ ℝ ℂ) sC uC
    rw [hF_sub]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 sC : Lp ℂ 2 (volume : Measure ℝ)) (𝓕 uC),
      fourier_sum_poissonConv_poissonLPBlock_ae φ n uC] with ξ hsub hFs
    rw [hsub, Pi.sub_apply, hFs]
    have hfac : ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * (𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ -
          (𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ =
        (((φ (((2 : ℝ) ^ n)⁻¹ • ξ) - 1 : ℝ)) : ℂ) * (𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [W, F2]; ring
  have htend_sq : Tendsto (fun n : ℕ ↦ ‖poissonLPPartialSum φ n u - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sub]
    have hdct := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (ξ : ℝ) ↦ (W ξ * F2 ξ) * (1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (fun ξ ↦ W ξ * F2 ξ)
      (fun n ↦ hint_full.aestronglyMeasurable.mul
        ((continuous_const.sub (φ.continuous.comp (continuous_const_smul _))).pow 2
          |>.aestronglyMeasurable))
      hint_full
      (fun n ↦ .of_forall fun ξ ↦ by
        have h01 : (1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 ≤ 1 := by
          nlinarith [φ.nonneg' (((2 : ℝ) ^ n)⁻¹ • ξ), φ.le_one (x := ((2 : ℝ) ^ n)⁻¹ • ξ)]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hW_nn ξ) (sq_nonneg _)) (sq_nonneg _))]
        exact mul_le_of_le_one_right (mul_nonneg (hW_nn ξ) (sq_nonneg _)) h01)
      (.of_forall fun ξ ↦ by
        have hφ1 : Tendsto (fun n : ℕ ↦ φ (((2 : ℝ) ^ n)⁻¹ • ξ)) atTop (𝓝 1) := by
          have hsum := (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat.comp
            (tendsto_add_atTop_nat 1)
          simpa only [Function.comp_def, φ.sum_inhomogeneousLittlewoodPaley_range] using hsum
        have h0 : Tendsto (fun n : ℕ ↦ (1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hφ1).pow 2
        simpa using h0.const_mul (W ξ * F2 ξ))
    simpa only [integral_zero] using hdct
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Two-sided `H^s` Plancherel equivalence for the Poisson–Littlewood–Paley decomposition.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and smoothness order `s ≥ 0`, there exist constants
`0 < c ≤ C` depending only on `φ` and `s` such that for every `u : RealFracSobolev ℝ s`, writing
`u_ℂ = Complex.ofRealCLM.compLp u.toLp`, the dyadic weighted `L²` series
`∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖poissonLPBlock φ j u_ℂ‖ ^ 2` is summable and satisfies
`c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖poissonLPBlock φ j u_ℂ‖ ^ 2 ≤ C * ‖u‖ ^ 2`. -/
theorem exists_norm_sq_realFracSobolev_equiv_poissonLP {s : ℝ} (hs : 0 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : RealFracSobolev ℝ s,
      let uC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp u.toLp
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2) ∧
        c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2 ∧
        ∑' j : ℕ, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  let ψ := φ.inhomogeneousLittlewoodPaley
  let dw : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (2 * s * (j : ℝ))
  have hdw_nn : ∀ j : ℕ, 0 ≤ dw j := fun _ ↦ by dsimp only [dw]; positivity
  obtain ⟨L, hL_disj⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    subst hL0
    have h00 := hL_disj 0 0 le_rfl 0
    simp [φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)] at h00
  set Emax : ℝ := Real.exp (2 * π * φ.rOut)
  let σ : ℕ → ℝ → ℝ := fun j ξ ↦ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) * ψ j ξ
  have hσ_sq : ∀ (j : ℕ) (ξ : ℝ), σ j ξ ^ 2 ≤ Emax ^ 2 := fun j ξ ↦ by
    have hb := poissonLPSymbolFun_bound φ j ξ
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hfinite_nz : ∀ ξ : ℝ, ∃ t : Finset ℕ, t.card ≤ L ∧ (∀ j ∉ t, ψ j ξ = 0) := by
    intro ξ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, ψ j ξ = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|ξ| / φ.rIn + 1)
      refine ⟨N + 1, fun j hj ↦ ?_⟩
      cases j with
      | zero => omega
      | succ k =>
        apply φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        rw [Real.norm_eq_abs]
        have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have hNle : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
        exact ((div_lt_iff₀ φ.rIn_pos).mp (by linarith : |ξ| / φ.rIn < (2 : ℝ) ^ k)).le
    set t : Finset ℕ := (Finset.range N).filter fun j ↦ ψ j ξ ≠ 0
    refine ⟨t, ?_, fun j hj ↦ ?_⟩
    · rcases t.eq_empty_or_nonempty with hte | htn
      · simp [hte]
      · have hsub : t ⊆ Finset.Ico (t.min' htn) (t.min' htn + L) := fun j hj ↦ by
          refine Finset.mem_Ico.2 ⟨t.min'_le j hj, lt_of_not_ge fun hjL ↦ ?_⟩
          exact mul_ne_zero (Finset.mem_filter.1 (t.min'_mem htn)).2
            (Finset.mem_filter.1 hj).2 (hL_disj _ _ hjL ξ)
        exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases hjN : j < N
      · by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjN, hne⟩)
      · exact hN j (Nat.not_lt.mp hjN)
  set C_upper_wt : ℝ := max 1 ((2 / φ.rIn) ^ (2 * s))
  set C_lower_wt : ℝ := 1 + (2 * π * φ.rOut) ^ (2 * s)
  let W : ℝ → ℝ := fun ξ ↦ 1 + (2 * π * |ξ|) ^ (2 * s)
  have hW_nn : ∀ ξ : ℝ, 0 ≤ W ξ := fun _ ↦ by dsimp only [W]; positivity
  have hCl : (1 : ℝ) ≤ C_lower_wt := by
    dsimp only [C_lower_wt]
    linarith [Real.rpow_nonneg (mul_nonneg (by positivity) φ.rOut_pos.le : 0 ≤ 2 * π * φ.rOut)
      (2 * s)]
  have hCu : (1 : ℝ) ≤ C_upper_wt := le_max_left _ _
  have hwt_upper : ∀ (j : ℕ) (ξ : ℝ), ψ j ξ ≠ 0 → dw j ≤ C_upper_wt * W ξ := by
    intro j ξ hne
    rcases j with _ | k
    · dsimp only [dw]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      have h2 : (1 : ℝ) ≤ W ξ := by
        dsimp only [W]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * π * |ξ|) (2 * s)]
      nlinarith
    · have hgt : (2 : ℝ) ^ k * φ.rIn < |ξ| := by
        by_contra hle; push Not at hle
        exact hne (φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
          (by simpa [Real.norm_eq_abs] using hle))
      have hpow : (2 : ℝ) ^ (k + 1 : ℕ) ≤ (2 / φ.rIn) * (2 * π * |ξ|) := by
        have h2 : (2 : ℝ) ^ k ≤ |ξ| / φ.rIn := (le_div_iff₀ φ.rIn_pos).2 hgt.le
        have h3 : (2 : ℝ) ^ (k + 1 : ℕ) ≤ (2 / φ.rIn) * |ξ| := by
          calc (2 : ℝ) ^ (k + 1 : ℕ) = 2 * (2 : ℝ) ^ k := by ring
            _ ≤ 2 * (|ξ| / φ.rIn) := by gcongr
            _ = (2 / φ.rIn) * |ξ| := by ring
        have h4 : |ξ| ≤ 2 * π * |ξ| :=
          le_mul_of_one_le_left (abs_nonneg ξ) (by linarith [Real.two_le_pi])
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_two φ.rIn_pos.le))
      dsimp only [dw]
      rw [show (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (k + 1 : ℕ)) ^ (2 * s) by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two, mul_comm]]
      calc ((2 : ℝ) ^ (k + 1 : ℕ)) ^ (2 * s)
          ≤ ((2 / φ.rIn) * (2 * π * |ξ|)) ^ (2 * s) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
        _ = (2 / φ.rIn) ^ (2 * s) * (2 * π * |ξ|) ^ (2 * s) :=
            Real.mul_rpow (div_nonneg zero_le_two φ.rIn_pos.le) (by positivity)
        _ ≤ C_upper_wt * (2 * π * |ξ|) ^ (2 * s) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ C_upper_wt * W ξ := by
            have hCnn : 0 ≤ C_upper_wt := zero_le_one.trans hCu
            dsimp only [W]; gcongr; linarith
  have hwt_lower : ∀ (j : ℕ) (ξ : ℝ), ψ j ξ ≠ 0 → W ξ ≤ C_lower_wt * dw j := by
    intro j ξ hne
    have hlt : |ξ| < (2 : ℝ) ^ j * φ.rOut := by
      by_contra hge; push Not at hge
      exact hne (φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
        (by simpa [Real.norm_eq_abs] using hge))
    have h2j_ge : (1 : ℝ) ≤ dw j := Real.one_le_rpow one_le_two (by positivity)
    have h1 : (2 * π * |ξ|) ^ (2 * s) ≤ (2 * π * φ.rOut) ^ (2 * s) * dw j := by
      calc (2 * π * |ξ|) ^ (2 * s)
          ≤ (2 * π * ((2 : ℝ) ^ j * φ.rOut)) ^ (2 * s) :=
            Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
        _ = ((2 * π * φ.rOut) * (2 : ℝ) ^ j) ^ (2 * s) := by ring_nf
        _ = (2 * π * φ.rOut) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (2 * s) :=
            Real.mul_rpow (mul_nonneg (by positivity) φ.rOut_pos.le) (by positivity)
        _ = (2 * π * φ.rOut) ^ (2 * s) * dw j := by
            dsimp only [dw]
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ)]
    dsimp only [C_lower_wt, W]; nlinarith [h1, h2j_ge]
  set c : ℝ := ((L : ℝ) * C_lower_wt)⁻¹
  set C : ℝ := (L : ℝ) * Emax ^ 2 * C_upper_wt
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hE1 : (1 : ℝ) ≤ Emax := Real.one_le_exp (mul_nonneg (by positivity) φ.rOut_pos.le)
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (by linarith) (by linarith))
  have hc_le_C : c ≤ C := by
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hEsq : (1 : ℝ) ≤ Emax ^ 2 := by nlinarith
    have hLE : (1 : ℝ) ≤ (L : ℝ) * Emax ^ 2 := by nlinarith
    exact hc1.trans (by dsimp only [C]; nlinarith)
  refine ⟨c, C, hc_pos, hc_le_C, fun u ↦ ?_⟩
  intro uC
  let F2 : ℝ → ℝ := fun ξ ↦ ‖(𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2
  have hF2_nn : ∀ ξ : ℝ, 0 ≤ F2 ξ := fun _ ↦ sq_nonneg _
  have hint2 : Integrable F2 volume := (Lp.memLp (𝓕 uC)).norm.integrable_sq
  obtain ⟨hint_full, hnorm_u_sq⟩ := realFracSobolev_norm_sq_eq_fourier_integral hs u
  set a : ℕ → ℝ := fun j ↦ dw j * ‖poissonLPBlock φ j uC‖ ^ 2
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ mul_nonneg (hdw_nn j) (sq_nonneg _)
  have hterm_eq : ∀ j : ℕ, a j = ∫ ξ : ℝ, dw j * σ j ξ ^ 2 * F2 ξ := fun j ↦ by
    dsimp only [a, σ, ψ, F2]
    rw [norm_sq_poissonLPBlock_eq_integral φ j uC, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hterm_int : ∀ j : ℕ, Integrable (fun ξ : ℝ ↦ dw j * σ j ξ ^ 2 * F2 ξ) volume := fun j ↦ by
    refine (hint2.const_mul (dw j * Emax ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · have hcont : Continuous (fun ξ : ℝ ↦ dw j * σ j ξ ^ 2) :=
        continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          (φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous).pow 2)
      exact hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (𝓕 uC)).norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ))]
      have h1 := hσ_sq j ξ; have h2 := hF2_nn ξ; have h3 := hdw_nn j
      gcongr
  have hsum_le : ∀ S : Finset ℕ, ∑ j ∈ S, a j ≤ C * ‖u‖ ^ 2 := by
    intro S
    simp_rw [hterm_eq]
    rw [← integral_finsetSum S fun j _ ↦ hterm_int j, hnorm_u_sq, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum S fun j _ ↦ hterm_int j)
      (hint_full.const_mul C) fun ξ ↦ ?_
    obtain ⟨t, ht_card, ht_zero⟩ := hfinite_nz ξ
    have hfilter : ∑ j ∈ S, dw j * σ j ξ ^ 2 * F2 ξ = ∑ j ∈ S ∩ t, dw j * σ j ξ ^ 2 * F2 ξ := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnt ↦ ?_
      simp [σ, ht_zero j fun h ↦ hjnt (Finset.mem_inter.2 ⟨hjS, h⟩)]
    rw [hfilter]
    have hCnn : 0 ≤ C_upper_wt := zero_le_one.trans hCu
    have hWξ : 0 ≤ W ξ := hW_nn ξ
    have hFξ : 0 ≤ F2 ξ := hF2_nn ξ
    calc ∑ j ∈ S ∩ t, dw j * σ j ξ ^ 2 * F2 ξ
        ≤ ∑ _j ∈ S ∩ t, Emax ^ 2 * C_upper_wt * W ξ * F2 ξ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hψ0 : ψ j ξ = 0
          · simp only [σ, hψ0, mul_zero, zero_pow two_ne_zero, zero_mul]; positivity
          · have hmul : dw j * σ j ξ ^ 2 ≤ Emax ^ 2 * C_upper_wt * W ξ := by
              calc dw j * σ j ξ ^ 2 ≤ (C_upper_wt * W ξ) * Emax ^ 2 :=
                    mul_le_mul (hwt_upper j ξ hψ0) (hσ_sq j ξ) (sq_nonneg _) (by positivity)
                _ = Emax ^ 2 * C_upper_wt * W ξ := by ring
            exact mul_le_mul_of_nonneg_right hmul hFξ
      _ = ((S ∩ t).card : ℝ) * (Emax ^ 2 * C_upper_wt * W ξ * F2 ξ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (Emax ^ 2 * C_upper_wt * W ξ * F2 ξ) := by
          have hcard : ((S ∩ t).card : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans ht_card
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (W ξ * F2 ξ) := by dsimp only [C]; ring
  have hsumb : Summable a := summable_of_sum_le ha_nonneg hsum_le
  have htsum_upper : ∑' j : ℕ, a j ≤ C * ‖u‖ ^ 2 := hsumb.tsum_le_of_sum_le hsum_le
  have htsum_lower : c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, a j := by
    have hpt_lower : ∀ ξ : ℝ, c * (W ξ * F2 ξ) ≤ ∑' j : ℕ, dw j * σ j ξ ^ 2 * F2 ξ := by
      intro ξ
      obtain ⟨t, ht_card, ht_zero⟩ := hfinite_nz ξ
      rw [tsum_eq_sum (s := t) fun j hj ↦ by simp [σ, ht_zero j hj]]
      have hsum_one : ∑ j ∈ t, ψ j ξ = 1 := by
        rw [← (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tsum_eq]
        exact (tsum_eq_sum fun j hj ↦ ht_zero j hj).symm
      have hcs : (1 : ℝ) ≤ (L : ℝ) * ∑ j ∈ t, ψ j ξ ^ 2 := by
        have h1 := sq_sum_le_card_mul_sum_sq (s := t) (f := fun j ↦ ψ j ξ)
        rw [hsum_one, one_pow] at h1
        have hcard : (t.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht_card
        exact h1.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hsum_wt : c * W ξ ≤ ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
        have hstep : W ξ * ∑ j ∈ t, ψ j ξ ^ 2 ≤ C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hψ0 : ψ j ξ = 0
          · simp [σ, hψ0]
          · have hexp1 : (1 : ℝ) ≤ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) :=
              Real.one_le_exp (by positivity)
            have hexp_sq : (1 : ℝ) ≤ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ^ 2 := by nlinarith
            calc W ξ * ψ j ξ ^ 2
                ≤ (C_lower_wt * dw j) * ψ j ξ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hwt_lower j ξ hψ0) (sq_nonneg _)
              _ ≤ (C_lower_wt * dw j) *
                    (Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ^ 2 * ψ j ξ ^ 2) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hexp_sq)
                    (mul_nonneg (by linarith) (hdw_nn j))
              _ = C_lower_wt * (dw j * σ j ξ ^ 2) := by dsimp only [σ]; ring
        have h2 : W ξ ≤ (L : ℝ) * C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
          calc W ξ = W ξ * 1 := (mul_one _).symm
            _ ≤ W ξ * ((L : ℝ) * ∑ j ∈ t, ψ j ξ ^ 2) := mul_le_mul_of_nonneg_left hcs (hW_nn ξ)
            _ = (L : ℝ) * (W ξ * ∑ j ∈ t, ψ j ξ ^ 2) := by ring
            _ ≤ (L : ℝ) * (C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (L : ℝ) * C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by ring
        dsimp only [c]
        rwa [inv_mul_le_iff₀ (mul_pos (by linarith) (by linarith))]
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsum_wt (hF2_nn ξ)
    have henn : ENNReal.ofReal (c * ‖u‖ ^ 2) ≤ ENNReal.ofReal (∑' j : ℕ, a j) := by
      rw [hnorm_u_sq, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_full.const_mul c)
          (.of_forall fun ξ ↦ mul_nonneg hc_pos.le (mul_nonneg (hW_nn ξ) (hF2_nn ξ))),
        ENNReal.ofReal_tsum_of_nonneg ha_nonneg hsumb]
      calc ∫⁻ ξ : ℝ, ENNReal.ofReal (c * (W ξ * F2 ξ))
          ≤ ∫⁻ ξ : ℝ, ∑' j : ℕ, ENNReal.ofReal (dw j * σ j ξ ^ 2 * F2 ξ) := by
            refine lintegral_mono fun ξ ↦ ?_
            obtain ⟨t, _, ht_zero⟩ := hfinite_nz ξ
            have hsumb_ξ : Summable (fun j : ℕ ↦ dw j * σ j ξ ^ 2 * F2 ξ) :=
              summable_of_ne_finset_zero (s := t) fun j hj ↦ by simp [σ, ht_zero j hj]
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ)) hsumb_ξ]
            exact ENNReal.ofReal_le_ofReal (hpt_lower ξ)
        _ = ∑' j : ℕ, ∫⁻ ξ : ℝ, ENNReal.ofReal (dw j * σ j ξ ^ 2 * F2 ξ) :=
            lintegral_tsum fun j ↦ (hterm_int j).aemeasurable.ennreal_ofReal
        _ = ∑' j : ℕ, ENNReal.ofReal (a j) := by
            congr 1; ext j
            rw [hterm_eq j, ← ofReal_integral_eq_lintegral_ofReal (hterm_int j)
              (.of_forall fun ξ ↦ mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ))]
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg ha_nonneg)).mp henn
  exact ⟨hsumb, htsum_lower, htsum_upper⟩

end SobolevEquivalence

/-! ### 4. Arbitrary-Order Off-Support Spatial Decay -/

section SpatialDecay

variable (φ : ContDiffBump (0 : ℝ))

/-- The smooth Schwartz kernel `K_j = 𝓕⁻ ψ_j` of the `j`-th Littlewood–Paley block `Δ_j`. -/
@[expose] def lpKernel (j : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpSchwartzSymbol φ j)

/-- Definitional unfolding of `Fourier.lpKernel`. -/
theorem lpKernel_def (j : ℕ) : lpKernel φ j = 𝓕⁻ (lpSchwartzSymbol φ j) := rfl

private lemma contDiff_poissonLPSymbol_succ (k : ℕ) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : |ξ| < (2 : ℝ) ^ k * φ.rIn
  · have hzero : (fun y : ℝ ↦
        Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |y|) *
          φ.inhomogeneousLittlewoodPaley (k + 1) y) =ᶠ[𝓝 ξ] 0 := by
      have hopen : IsOpen {y : ℝ | |y| < (2 : ℝ) ^ k * φ.rIn} :=
        isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hξ] with y hy
      simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (by simpa [Real.norm_eq_abs] using hy.le)]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · push Not at hξ
    have hne : ξ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hξ
      linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) φ.rIn_pos]
    have habs_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ |y|) ξ := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hneg] with y hy
        exact abs_of_neg hy
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt' (0 : ℝ)).mem_nhds hpos] with y hy
        exact abs_of_pos hy
    exact ((Real.contDiff_exp.contDiffAt.comp ξ (contDiffAt_const.mul habs_cd)).mul
      (φ.contDiff_inhomogeneousLittlewoodPaley (k + 1)).contDiffAt)

private lemma hasCompactSupport_poissonLPSymbol_succ (k : ℕ) :
    HasCompactSupport (fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ((2 : ℝ) ^ (k + 1) * φ.rOut))
    fun ξ hξ ↦ ?_
  have hge : (2 : ℝ) ^ (k + 1) * φ.rOut ≤ ‖ξ‖ :=
    (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hge]

/-- For `j = k + 1 ≥ 1`, the Poisson-unsmoothed symbol
`σ_{k+1}(ξ) = exp (2π · 2^{-(k+1)} |ξ|) · ψ_{k+1}(ξ)` vanishes in a neighborhood of `0`, so it is
smooth and compactly supported, hence a Schwartz function. -/
def poissonLPSchwartzSymbolSucc (k : ℕ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_poissonLPSymbol_succ φ k).toSchwartzMap
    (contDiff_poissonLPSymbol_succ φ k)

/-- Pointwise evaluation of `Fourier.poissonLPSchwartzSymbolSucc`. -/
@[simp] theorem poissonLPSchwartzSymbolSucc_apply (k : ℕ) (ξ : ℝ) :
    poissonLPSchwartzSymbolSucc φ k ξ =
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- The smooth Schwartz kernel `K^{\mathrm{P}}_{k+1} = 𝓕⁻ σ_{k+1}` of the `(k + 1)`-st
Poisson-unsmoothed dyadic block `g_{k+1}`. -/
@[expose] def poissonLPKernel (k : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (poissonLPSchwartzSymbolSucc φ k)

/-- Definitional unfolding of `Fourier.poissonLPKernel`. -/
theorem poissonLPKernel_def (k : ℕ) :
    poissonLPKernel φ k = 𝓕⁻ (poissonLPSchwartzSymbolSucc φ k) := rfl

private lemma fourierInv_dyadic_rescale (g₀ g : 𝓢(ℝ, ℂ)) (k : ℕ)
    (hsub : ∀ ξ : ℝ, g ξ = g₀ (((2 : ℝ) ^ k)⁻¹ * ξ)) (x : ℝ) :
    (𝓕⁻ g : 𝓢(ℝ, ℂ)) x = ((2 : ℝ) ^ k : ℂ) * (𝓕⁻ g₀ : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ k * x) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq']
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp_rw [hsub]
  have hchg := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (↑(2 * π * inner ℝ u ((2 : ℝ) ^ k * x)) * Complex.I) • g₀ u)
    (((2 : ℝ) ^ k)⁻¹)
  simp only [inv_inv, abs_of_pos h2k] at hchg
  rw [← Complex.ofReal_pow, ← Complex.real_smul, ← hchg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp [h2k.ne']

/-- Exact dyadic rescaling of `lpKernel (k + 1)`: `K_{k+1}(x) = 2^k · K_1(2^k x)`. -/
theorem lpKernel_succ_apply (k : ℕ) (x : ℝ) :
    lpKernel φ (k + 1) x = ((2 : ℝ) ^ k : ℂ) * lpKernel φ 1 ((2 : ℝ) ^ k * x) :=
  fourierInv_dyadic_rescale (lpSchwartzSymbol φ 1) (lpSchwartzSymbol φ (k + 1)) k (fun ξ ↦ by
    rw [lpSchwartzSymbol_apply, lpSchwartzSymbol_apply,
      φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply, smul_eq_mul]) x

/-- Exact dyadic rescaling of `poissonLPKernel k`: `K^P_{k+1}(x) = 2^k · K^P_1(2^k x)`. -/
theorem poissonLPKernel_apply_eq_rescale (k : ℕ) (x : ℝ) :
    poissonLPKernel φ k x = ((2 : ℝ) ^ k : ℂ) * poissonLPKernel φ 0 ((2 : ℝ) ^ k * x) :=
  fourierInv_dyadic_rescale (poissonLPSchwartzSymbolSucc φ 0)
    (poissonLPSchwartzSymbolSucc φ k) k (fun ξ ↦ by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [poissonLPSchwartzSymbolSucc_apply, poissonLPSchwartzSymbolSucc_apply,
        φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply, smul_eq_mul]
      congr 3
      rw [abs_mul, abs_inv, abs_of_pos h2k]
      have hpow : ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ 1)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm, pow_one]
      rw [hpow]
      ring) x

/-- On `L²(ℝ, ℂ)`, `lpBlock φ j f` agrees a.e. with convolution against `lpKernel φ j`. -/
theorem lpBlock_ae_eq_integral (j : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lpBlock φ j f =ᵐ[volume] fun x : ℝ ↦ ∫ y : ℝ, lpKernel φ j (x - y) * f y := by
  simpa only [lpBlock_def, lpSymbol, lpKernel_def, smul_eq_mul] using
    (lpSchwartzSymbol φ j).coeFn_fourierMultiplierCLM_toLp f

/-- On `L²(ℝ, ℂ)`, `poissonLPBlock φ (k + 1) f` agrees a.e. with convolution against
`poissonLPKernel φ k`. -/
theorem poissonLPBlock_succ_ae_eq_integral (k : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonLPBlock φ (k + 1) f =ᵐ[volume]
      fun x : ℝ ↦ ∫ y : ℝ, poissonLPKernel φ k (x - y) * f y := by
  have hsym : poissonLPSymbol φ (k + 1) = (poissonLPSchwartzSymbolSucc φ k).toLp ∞ := by
    apply Lp.ext
    filter_upwards [poissonLPSymbol_ae φ (k + 1),
      (poissonLPSchwartzSymbolSucc φ k).coeFn_toLp ∞] with ξ h1 h2
    rw [h1, h2, poissonLPSchwartzSymbolSucc_apply]
  rw [poissonLPBlock_def, hsym]
  simpa only [poissonLPKernel_def, smul_eq_mul] using
    (poissonLPSchwartzSymbolSucc φ k).coeFn_fourierMultiplierCLM_toLp f

private lemma exists_schwartz_rescaled_conv_decay (K₀ : 𝓢(ℝ, ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := K₀.decay 0 0
  obtain ⟨B₁, _, hB₁⟩ := K₀.decay 1 0
  obtain ⟨BM, _, hBM⟩ := K₀.decay M 0
  obtain ⟨BM1, _, hBM1⟩ := K₀.decay (M + 1) 0
  set B : ℝ := max (max B₀ B₁) (max BM BM1)
  have hB_pos : 0 < B := lt_of_lt_of_le (lt_of_lt_of_le hB₀_pos (le_max_left _ _)) (le_max_left _ _)
  have hK0_bd : ∀ u : ℝ,
      (1 + |u|) * (1 + (2 * |u|) ^ M) * ‖K₀ u‖ ≤ 4 * (2 : ℝ) ^ M * B := fun u ↦ by
    have h0 : ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hB₀ u)
      ((le_max_left _ _).trans (le_max_left _ _))
    have h1 : |u| * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB₁ u)
      ((le_max_right _ _).trans (le_max_left _ _))
    have hM : |u| ^ M * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBM u)
      ((le_max_left _ _).trans (le_max_right _ _))
    have hM1 : |u| ^ (M + 1) * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBM1 u)
      ((le_max_right _ _).trans (le_max_right _ _))
    have hexp : (1 + |u|) * (1 + (2 * |u|) ^ M) * ‖K₀ u‖ =
        ‖K₀ u‖ + |u| * ‖K₀ u‖ + (2 : ℝ) ^ M * (|u| ^ M * ‖K₀ u‖) +
          (2 : ℝ) ^ M * (|u| ^ (M + 1) * ‖K₀ u‖) := by rw [mul_pow, pow_succ]; ring
    have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ one_le_two
    rw [hexp]; nlinarith [h0, h1, hM, hM1, h2M, hB_pos]
  have hinv_le : ∀ u : ℝ, ((1 + |u|)⁻¹) ^ 2 ≤ (1 + u ^ 2)⁻¹ := fun u ↦ by
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg u, show (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 by rw [add_sq, sq_abs]; ring]
  have hint0 : Integrable (fun u : ℝ ↦ ((1 + |u|)⁻¹) ^ 2) volume :=
    integrable_inv_one_add_sq.mono'
      ((((continuous_const.add continuous_abs).inv₀
        fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (abs_nonneg u)).ne').pow 2).aestronglyMeasurable)
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hinv_le u)
  have hL2_inv : ∫ u : ℝ, ((1 + |u|)⁻¹) ^ 2 ≤ π :=
    (integral_mono hint0 integrable_inv_one_add_sq hinv_le).trans_eq integral_univ_inv_one_add_sq
  set C : ℝ := 4 * (2 : ℝ) ^ M * B * Real.sqrt π
  refine ⟨C, by positivity, fun k R f hsupp x hx ↦ ?_⟩
  set d : ℝ := |x| - R
  have hd_pos : 0 < d := by linarith
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  have hdist : ∀ y : ℝ, |y| ≤ R → d ≤ |x - y| := fun y hy ↦ by
    have htri : |x| ≤ |x - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (x - y) y
    linarith
  set g : ℝ → ℝ := fun y ↦ (1 + (2 : ℝ) ^ k * |x - y|)⁻¹
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id).abs)).inv₀
      fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h2k.le (abs_nonneg _))).ne'
  have hg_sq_int : Integrable (fun y : ℝ ↦ g y ^ 2) volume :=
    ((hint0.comp_mul_left' h2k.ne').comp_sub_left x).congr
      (.of_forall fun y ↦ by dsimp only [g]; rw [abs_mul, abs_of_pos h2k])
  have hg_sq_le : ∫ y : ℝ, g y ^ 2 ≤ ((2 : ℝ) ^ k)⁻¹ * π := by
    have hsub_eq : ∫ y : ℝ, g y ^ 2 = ∫ t : ℝ, ((1 + |(2 : ℝ) ^ k * t|)⁻¹) ^ 2 := by
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun t : ℝ ↦ ((1 + |(2 : ℝ) ^ k * t|)⁻¹) ^ 2) (volume : Measure ℝ) x]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [g]; rw [abs_mul, abs_of_pos h2k])
    rw [hsub_eq, Measure.integral_comp_mul_left (fun u : ℝ ↦ ((1 + |u|)⁻¹) ^ 2) ((2 : ℝ) ^ k),
      abs_of_pos (inv_pos.mpr h2k), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hL2_inv (by positivity)
  have hg_mem2 : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 hg_sq_int
  have hnorm_g : ‖hg_mem2.toLp g‖ ≤ Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [l2_norm_sq_eq_integral]
    refine (integral_congr_ae ?_).trans_le hg_sq_le
    filter_upwards [hg_mem2.coeFn_toLp] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  set K_const : ℝ := 4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ k / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M))
  have hae_bound : ∀ᵐ y ∂(volume : Measure ℝ),
      ‖(((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤ K_const * (g y * ‖f y‖) := by
    filter_upwards [hsupp] with y hy
    by_cases hyR : R < |y|
    · rw [hy hyR]; simp
    · push Not at hyR
      set u : ℝ := (2 : ℝ) ^ k * (x - y)
      have hu_abs : |u| = (2 : ℝ) ^ k * |x - y| := by dsimp only [u]; rw [abs_mul, abs_of_pos h2k]
      have h2u_ge : (2 : ℝ) ^ (k + 1) * d ≤ 2 * |u| := by
        rw [hu_abs, pow_succ]; nlinarith [hdist y hyR, h2k]
      have hden_le : 1 + ((2 : ℝ) ^ (k + 1) * d) ^ M ≤ 1 + (2 * |u|) ^ M := by gcongr
      have hK_le2 : ‖K₀ u‖ ≤ (4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y := by
        calc ‖K₀ u‖ ≤ 4 * (2 : ℝ) ^ M * B / ((1 + |u|) * (1 + (2 * |u|) ^ M)) := by
              rw [le_div_iff₀ (by positivity)]; linarith [hK0_bd u]
          _ ≤ 4 * (2 : ℝ) ^ M * B / ((1 + |u|) * (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hden_le (by positivity))
          _ = (4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y := by
              dsimp only [g]; rw [hu_abs, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
      calc (2 : ℝ) ^ k * ‖K₀ u‖ * ‖f y‖
          ≤ (2 : ℝ) ^ k *
              ((4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y) * ‖f y‖ := by
            gcongr
        _ = K_const * (g y * ‖f y‖) := by dsimp only [K_const]; ring
  have hcs_int : ∫ y : ℝ, g y * ‖f y‖ ≤ Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖ := by
    have h1 : ∫ y : ℝ, g y * ‖f y‖ =
        ⟪hg_mem2.toLp g, (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem2.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_f : ‖(Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)‖ = ‖f‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with y hy
      rw [hy, Real.norm_of_nonneg (norm_nonneg _)]
    have hinner := h1.trans_le ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    rw [hnorm_f] at hinner
    exact hinner.trans (mul_le_mul_of_nonneg_right hnorm_g (norm_nonneg f))
  have hint_lhs : Integrable (fun y : ℝ ↦
      (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y) volume := by
    have h1 : MemLp (fun t : ℝ ↦ K₀ ((2 : ℝ) ^ k * t)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        (K₀.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).2
        (((K₀.memLp 2 volume).norm.integrable_sq).comp_mul_left' h2k.ne')
    exact ((h1.comp_measurePreserving (volume.measurePreserving_sub_left x)).const_mul
      ((2 : ℝ) ^ k : ℂ)).integrable_mul (Lp.memLp f)
  calc ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖
      ≤ ∫ y : ℝ, ‖(((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, K_const * (g y * ‖f y‖) :=
        integral_mono_ae hint_lhs.norm ((hg_mem2.integrable_mul (Lp.memLp f).norm).const_mul _)
          hae_bound
    _ = K_const * ∫ y : ℝ, g y * ‖f y‖ := integral_const_mul _ _
    _ ≤ K_const * (Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hcs_int (by positivity)
    _ ≤ C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * ‖f‖ := by
        have hsqrt_le : Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) ≤ Real.sqrt π :=
          Real.sqrt_le_sqrt (by nlinarith [inv_le_one_of_one_le₀ h2k_ge, Real.pi_pos])
        have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith
        dsimp only [K_const, C]
        have h1 : 4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ k / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) *
            (Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖) ≤
            4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) *
              (Real.sqrt π * ‖f‖) := by gcongr
        linarith

private lemma one_add_rpow_le_two_mul_one_add_pow_ceil {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) :
    1 + t ^ M ≤ 2 * (1 + t ^ ⌈M⌉₊) := by
  by_cases ht1 : t ≤ 1
  · have hle1 : t ^ M ≤ 1 := Real.rpow_le_one ht ht1 hM
    have hnn : 0 ≤ t ^ ⌈M⌉₊ := pow_nonneg ht _
    linarith
  · push Not at ht1
    have hle : t ^ M ≤ t ^ ⌈M⌉₊ := by
      rw [← Real.rpow_natCast t ⌈M⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil M)
    have hnn : 0 ≤ t ^ ⌈M⌉₊ := pow_nonneg ht _
    linarith

private lemma exists_schwartz_rescaled_conv_decay_rpow (K₀ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_schwartz_rescaled_conv_decay K₀ ⌈M⌉₊
  refine ⟨2 * C₀, by positivity, fun k R f hsupp x hx ↦ ?_⟩
  set t : ℝ := (2 : ℝ) ^ (k + 1) * (|x| - R)
  have ht : 0 < t := mul_pos (by positivity) (sub_pos.mpr hx)
  have hden := one_add_rpow_le_two_mul_one_add_pow_ceil hM ht.le
  have hfrac : (2 : ℝ) ^ (k + 1) / (1 + t ^ ⌈M⌉₊) ≤
      2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) := by
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (1 + t ^ M) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + t ^ M).ne']
      _ ≤ ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (2 * (1 + t ^ ⌈M⌉₊)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = 2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (1 + t ^ ⌈M⌉₊) := by ring
  calc ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖
      ≤ C₀ * ((2 : ℝ) ^ (k + 1) / (1 + t ^ ⌈M⌉₊)) * ‖f‖ := hbd k f hsupp x hx
    _ ≤ C₀ * (2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M))) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hC₀.le) (norm_nonneg f)
    _ = (2 * C₀) * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * ‖f‖ := by ring

/-- **Arbitrary-order off-support spatial decay of Littlewood–Paley blocks.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and real decay order `0 ≤ M`, there exists `C > 0`
(depending only on `φ` and `M`) such that for every `k : ℕ`, `R : ℝ`, `f ∈ L²(ℝ, ℂ)` vanishing
a.e. outside `[-R, R]`, and `x : ℝ` with `R < |x|`,
`‖∫ y, lpKernel φ (k + 1) (x - y) * f y‖ ≤ C * (2^{k+1} / (1 + (2^{k+1} * (|x| - R))^M)) * ‖f‖`. -/
theorem exists_norm_lpKernel_conv_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, lpKernel φ (k + 1) (x - y) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_schwartz_rescaled_conv_decay_rpow (lpKernel φ 1) hM
  refine ⟨C, hC, fun k R f hsupp x hx ↦ ?_⟩
  have hcongr : (∫ y : ℝ, lpKernel φ (k + 1) (x - y) * f y) =
      ∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * lpKernel φ 1 ((2 : ℝ) ^ k * (x - y))) * f y :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [lpKernel_succ_apply])
  rw [hcongr]
  exact hbd k f hsupp x hx

/-- **Arbitrary-order off-support spatial decay of Poisson-unsmoothed Littlewood–Paley blocks.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and real decay order `0 ≤ M`, there exists `C > 0`
(depending only on `φ` and `M`) such that for every `k : ℕ`, `R : ℝ`, `f ∈ L²(ℝ, ℂ)` vanishing
a.e. outside `[-R, R]`, and `x : ℝ` with `R < |x|`,
`‖∫ y, poissonLPKernel φ k (x - y) * f y‖ ≤ C * (2^{k+1} / (1 + (2^{k+1} * (|x| - R))^M)) * ‖f‖`. -/
theorem exists_norm_poissonLPKernel_conv_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, poissonLPKernel φ k (x - y) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_schwartz_rescaled_conv_decay_rpow (poissonLPKernel φ 0) hM
  refine ⟨C, hC, fun k R f hsupp x hx ↦ ?_⟩
  have hcongr : (∫ y : ℝ, poissonLPKernel φ k (x - y) * f y) =
      ∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * poissonLPKernel φ 0 ((2 : ℝ) ^ k * (x - y))) * f y :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [poissonLPKernel_apply_eq_rescale])
  rw [hcongr]
  exact hbd k f hsupp x hx

end SpatialDecay

end Fourier
