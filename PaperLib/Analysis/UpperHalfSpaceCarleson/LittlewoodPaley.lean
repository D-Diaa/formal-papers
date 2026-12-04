module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonRepresentation

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Littlewood–Paley Energy Identity and Lusin Kernel Bounds for Poisson Extensions

This module establishes the Fourier-analytic `L²` Littlewood–Paley identities for Poisson
extensions on `E × (0, ∞)` and the pointwise and `L¹` Lusin area-function bounds for derivatives
of the Poisson kernel (`\label{prop:uhc-lusin-kernel}`):

1. **Exact Littlewood–Paley `L²` identity** (`integral_totalGradNormSq_poissonExtension_mul`) and
   its **polarized inner-product form** (`integral_inner_gradient_poissonExtension_mul`): for
   `[Nontrivial E]` and `f, g ∈ L²(E, ℝ)`,
   `∫_E ∫_{Ioi 0} ⟪∇_{x, t} P_t f(x), ∇_{x, t} P_t g(x)⟫ t dt dx = (1 / 2) ∫_E f(x) g(x) dx`.
2. **Lusin area functional** `eLusinAreaFunctional` / `lusinAreaFunctional` and sharp
   pointwise & `L¹` kernel bounds (`\label{prop:uhc-lusin-kernel}`) for `α ∈ (-1, 0]`.

## Main declarations

* `MeasureTheory.integrable_totalGradNormSq_poissonExtension_mul`,
  `MeasureTheory.integral_totalGradNormSq_poissonExtension_mul`,
  `MeasureTheory.integral_inner_gradient_poissonExtension_mul`.
* `MeasureTheory.eLusinAreaFunctional`, `MeasureTheory.lusinAreaFunctional`,
  `MeasureTheory.lusinAreaFunctional_fderiv_poissonKernel_le`,
  `MeasureTheory.integral_lusinAreaFunctional_fderiv_poissonKernel_le`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff Convolution ENNReal FourierTransform NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_lp {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

private abbrev inlLp' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)

private abbrev inrLp' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E ℝ)

private lemma hasFDerivAt_toLp_fst' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (t : ℝ) :
    HasFDerivAt (fun b : E ↦ WithLp.toLp 2 (b, t)) (inlLp' E) x := by
  have h1 := ((inlLp' E).hasFDerivAt (x := x)).fun_add
    (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) x)
  rw [show (fun b : E ↦ inlLp' E b + WithLp.toLp 2 ((0 : E), t)) = fun b ↦ WithLp.toLp 2 (b, t)
    from funext fun b ↦ withLp_ext_lp (by simp [inlLp']) (by simp [inlLp'])] at h1
  simpa using h1

private lemma hasDerivAt_toLp_snd' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) (WithLp.toLp 2 ((0 : E), 1)) t := by
  have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) t).fun_add
    ((inrLp' E).hasFDerivAt (x := t))).hasDerivAt
  rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + inrLp' E s) = fun s ↦ WithLp.toLp 2 (x, s)
    from funext fun s ↦ withLp_ext_lp (by simp [inrLp']) (by simp [inrLp'])] at h1
  simpa [inrLp'] using h1

/-! ### 1. Fourier transforms of Poisson kernel derivatives and Parseval convolution identity -/

section LittlewoodPaley

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_ofReal_complex {f : E → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : E ↦ (f x : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' hf

/-- Any `f ∈ L²(E, ℝ)` satisfies the Poisson tail condition `∫ (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞`.
-/
theorem integrable_poisson_tail_of_memLp_two {f : E → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
  have hcont_w : Continuous (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) :=
    (continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (1 : ℝ) + ‖y‖ ≠ 0 by linarith [norm_nonneg y])
  have hwt2 : MemLp (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hcont_w.aestronglyMeasurable]
    have hjp : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
      simpa only [one_pow, show -((finrank ℝ E : ℝ) + 1) = -(2 * ((finrank ℝ E : ℝ) + 1)) / 2 by
        ring] using TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) one_ne_zero
          (show (finrank ℝ E : ℝ) < 2 * ((finrank ℝ E : ℝ) + 1) by
            linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    refine hjp.mono' (hcont_w.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast ((1 + ‖y‖) ^ _) 2, ← Real.rpow_mul (by positivity),
      show -((finrank ℝ E : ℝ) + 1) * (2 : ℕ) = (2 : ℕ) * -((finrank ℝ E : ℝ) + 1) by ring,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  exact hwt2.integrable_mul hf.norm

/-- Fourier transform of the spatial directional derivative `x ↦ fderiv (poissonKernel t) x v`. -/
private lemma fourier_spatialFDeriv_poissonKernel {t : ℝ} (ht : 0 < t) (v ξ : E) :
    𝓕 (fun x : E ↦ (fderiv ℝ (fun y ↦ poissonKernel t y) x v : ℂ)) ξ =
      (2 * Real.pi * Complex.I * ⟪ξ, v⟫_ℝ : ℂ) * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) := by
  have hd (y : E) : DifferentiableAt ℝ (fun z : E ↦ poissonKernel t z) y :=
    show DifferentiableAt ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w) ∘
        fun b : E ↦ WithLp.toLp 2 (b, t)) y from
      ((contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 (y, t) ∈ _ from ht))).differentiableAt (by simp)).comp y
        (hasFDerivAt_toLp_fst' y t).differentiableAt
  have hdiff_c : Differentiable ℝ (fun y : E ↦ (poissonKernel t y : ℂ)) := fun y ↦
    Complex.ofRealCLM.differentiableAt.comp y (hd y)
  have hfd_c (y : E) : fderiv ℝ (fun z : E ↦ (poissonKernel t z : ℂ)) y =
      Complex.ofRealCLM.comp (fderiv ℝ (fun z : E ↦ poissonKernel t z) y) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
  have hfd_int : Integrable (fderiv ℝ (fun z : E ↦ (poissonKernel t z : ℂ))) volume := by
    rw [show fderiv ℝ (fun z : E ↦ (poissonKernel t z : ℂ)) = fun y ↦
        (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)
          (fderiv ℝ (fun z : E ↦ poissonKernel t z) y) from funext hfd_c]
    exact (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).integrable_comp
      (integrable_spatialFDeriv_poissonKernel ht)
  have h := TauCeti.fourier_fderiv_apply (integrable_poissonKernel ht).ofReal hdiff_c hfd_int v ξ
  rw [fourier_poissonKernel ht ξ, smul_eq_mul] at h
  convert h using 2
  ext x; rw [hfd_c x]; rfl

/-- Fourier transform of the time derivative `x ↦ ∂_t P_t(x)`. -/
private lemma fourier_timeDeriv_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ ((deriv (fun s : ℝ ↦ poissonKernel s x) t : ℝ) : ℂ)) ξ =
      ((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  have hderiv : HasDerivAt (fun s : ℝ ↦ 𝓕 (fun x : E ↦ (poissonKernel s x : ℂ)) ξ)
      (𝓕 (fun x : E ↦ ((deriv (fun τ : ℝ ↦ poissonKernel τ x) t : ℝ) : ℂ)) ξ) t := by
    simp_rw [Real.fourier_eq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ Real.fourierChar (-(⟪x, ξ⟫_ℝ)) • (poissonKernel s x : ℂ))
      (F' := fun s x ↦ Real.fourierChar (-(⟪x, ξ⟫_ℝ)) •
        ((deriv (fun τ : ℝ ↦ poissonKernel τ x) s : ℝ) : ℂ))
      (ball_mem_nhds t (half_pos ht)) ?_ ?_ ?_ ?_
      ((integrable_norm_add_rpow_neg (half_pos ht)).const_mul C) ?_).2
    · exact eventually_of_mem (ball_mem_nhds t (half_pos ht)) fun s hs ↦ by
        have hs0 : 0 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
        exact (Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
          (Complex.continuous_ofReal.comp (continuous_poissonKernel hs0)).aestronglyMeasurable
    · refine ((integrable_poissonKernel ht).mono' ?_ (.of_forall fun x ↦ ?_))
      · exact (Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
          (Complex.continuous_ofReal.comp (continuous_poissonKernel ht)).aestronglyMeasurable
      · simp [Circle.smul_def, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos ht x).le]
    · exact (Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
        (integrable_timeDeriv_poissonKernel ht).ofReal.aestronglyMeasurable
    · refine .of_forall fun x s hs ↦ ?_
      have hs0 : t / 2 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
      have hs_pos : 0 < s := (half_pos ht).trans hs0
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 (x, s) ∈ _ from hs_pos))).differentiableAt (by simp)
      have hcomp_t : (fun τ : ℝ ↦ poissonKernel τ x) =
          toUpperHalfSpace (fun (y : E) (τ : ℝ) ↦ poissonKernel τ y) ∘
            fun τ : ℝ ↦ WithLp.toLp 2 (x, τ) := rfl
      rw [hcomp_t, (hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toLp_snd' x s)).deriv]
      have h1 := (fderiv ℝ (toUpperHalfSpace (fun (y : E) (τ : ℝ) ↦ poissonKernel τ y))
        (WithLp.toLp 2 (x, s))).le_opNorm (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
      rw [show ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 by simp, mul_one] at h1
      exact h1.trans ((hbd x hs_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) hC.le))
    · refine .of_forall fun x s hs ↦ ?_
      have hs0 : 0 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
      have hdiff : DifferentiableAt ℝ (fun τ : ℝ ↦ poissonKernel τ x) s :=
        show DifferentiableAt ℝ (toUpperHalfSpace (fun (y : E) (τ : ℝ) ↦ poissonKernel τ y) ∘
            fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) s from
          ((contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
            (show WithLp.toLp 2 (x, s) ∈ _ from hs0))).differentiableAt (by simp)).comp s
            (hasDerivAt_toLp_snd' x s).differentiableAt
      have hof : HasDerivAt (fun τ : ℝ ↦ (poissonKernel τ x : ℂ))
          ((deriv (fun τ : ℝ ↦ poissonKernel τ x) s : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
      exact hof.const_smul (Real.fourierChar (-(⟪x, ξ⟫_ℝ)))
  have hrhs : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-(2 * Real.pi * s * ‖ξ‖))) : ℂ))
      ((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi * s * ‖ξ‖)) (-(2 * Real.pi * ‖ξ‖)) t := by
      have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).mul_const ‖ξ‖).neg
      exact (h.congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_exp _).comp t h1)).congr_deriv
      (by simp only [Complex.ofRealCLM_apply]; congr 1; ring)
  have hev : (fun s : ℝ ↦ 𝓕 (fun x : E ↦ (poissonKernel s x : ℂ)) ξ) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((Real.exp (-(2 * Real.pi * s * ‖ξ‖))) : ℂ) :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ fourier_poissonKernel hs ξ
  exact (hderiv.congr_of_eventuallyEq hev.symm).unique hrhs

/-- Fourier-multiplier identification for `L¹` convolution on `L²(E, ℂ)`. -/
private lemma fourier_convolutionLp_ae_eq {k : E → ℝ} (hk : Integrable k volume)
    (g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume g) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * (𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hmk_bdd : MemLp (fun ξ : E ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ) (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound (hk.ofReal.continuous_fourier.aestronglyMeasurable) (∫ x, ‖(k x : ℂ)‖)
      (.of_forall fun ξ ↦ VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
  set m : Lp ℂ (⊤ : ℝ≥0∞) (volume : Measure E) := hmk_bdd.toLp _
  have hT_eq : (fun u : Lp ℂ 2 (volume : Measure E) ↦
        TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume u) =
      fun u ↦ Lp.fourierMultiplierCLM (E := E) ℂ m u := by
    refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).equalizer
      (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume).continuous
      (Lp.fourierMultiplierCLM (E := E) ℂ m).continuous (funext fun φ ↦ ?_)
    change TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume (φ.toLp 2) =
      Lp.fourierMultiplierCLM (E := E) ℂ m (φ.toLp 2)
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    change 𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume (φ.toLp 2)) =
      𝓕 (Lp.fourierMultiplierCLM (E := E) ℂ m (φ.toLp 2))
    rw [Lp.fourier_fourierMultiplierCLM]
    have hφ_toLp : φ.toLp 2 = (φ.memLp 2).toLp (φ : E → ℂ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2).coeFn_toLp.symm)
    have hconv_eq : (fun x : E ↦ ∫ y : E, k (x - y) • φ y) =
        convolution (fun x : E ↦ (k x : ℂ)) (φ : E → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext x
      rw [convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      rw [← integral_sub_left_eq_self (fun y ↦ (k y : ℂ) * φ (x - y)) volume x]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [Complex.real_smul, sub_sub_cancel]
    have hconv_int : Integrable (fun x : E ↦ ∫ y : E, k (x - y) • φ y) volume := by
      rw [hconv_eq]
      exact hk.ofReal.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) φ.integrable
    have hconv_ae : (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        (φ.toLp 2) : E → ℂ) =ᵐ[volume] fun x ↦ ∫ y : E, k (x - y) • φ y := by
      rw [hφ_toLp]
      filter_upwards [TauCeti.convolutionLp_ae_eq_convolution (F := ℂ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk (φ.memLp 2)] with x hx
      rw [hx, convolution_lsmul_swap]
    have hconv_memLp2 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) • φ y) 2 volume :=
      (Lp.memLp _).ae_eq hconv_ae
    have hL_ae : ((𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        (φ.toLp 2)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * 𝓕 (φ : E → ℂ) ξ := by
      have h1 : TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
          (φ.toLp 2) = hconv_memLp2.toLp _ :=
        Lp.ext (hconv_ae.trans hconv_memLp2.coeFn_toLp.symm)
      rw [h1]
      filter_upwards [hconv_int.coeFn_fourier_toLp hconv_memLp2] with ξ hξ
      rw [hξ, hconv_eq]
      have hft := Real.fourier_mul_convolution_eq hk.ofReal φ.integrable ξ
      convert hft using 2
    have hR_ae : ((m • 𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * 𝓕 (φ : E → ℂ) ξ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (φ.toLp 2)), hmk_bdd.coeFn_toLp,
        (φ.integrable.coeFn_fourier_toLp (φ.memLp 2))] with ξ h1 h2 h3
      rw [h1]
      change (m : E → ℂ) ξ * (𝓕 (φ.toLp 2) : Lp ℂ 2 volume) ξ = _
      rw [h2, hφ_toLp, h3]
    exact Lp.ext (hL_ae.trans hR_ae.symm)
  rw [congrFun hT_eq g, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 g), hmk_bdd.coeFn_toLp] with ξ h1 h2
  rw [h1]
  change (m : E → ℂ) ξ * (𝓕 g : Lp ℂ 2 volume) ξ = _
  rw [h2]

/-- Parseval `L²` inner product for two `L¹` convolutions of `L²(E, ℝ)` functions. -/
private lemma integral_convolution_mul_convolution_eq {k₁ k₂ : E → ℝ}
    (hk₁ : Integrable k₁ volume) (hk₂ : Integrable k₂ volume)
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : E, (∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) =
      (∫ ξ : E, (𝓕 (fun x : E ↦ (k₁ x : ℂ)) ξ *
          (𝓕 ((memLp_ofReal_complex hf).toLp (fun x ↦ (f x : ℂ))) : Lp ℂ 2 volume) ξ) *
        star (𝓕 (fun x : E ↦ (k₂ x : ℂ)) ξ *
          (𝓕 ((memLp_ofReal_complex hg).toLp (fun x ↦ (g x : ℂ))) : Lp ℂ 2 volume) ξ)).re := by
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex hf).toLp (fun x ↦ (f x : ℂ))
  set G : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex hg).toLp (fun x ↦ (g x : ℂ))
  set KF := TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k₁ volume F
  set KG := TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k₂ volume G
  have hconv_ae (k : E → ℝ) (hk : Integrable k volume) (h : E → ℝ) (hh : MemLp h 2 volume) :
      (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        ((memLp_ofReal_complex hh).toLp (fun x ↦ (h x : ℂ))) : E → ℂ) =ᵐ[volume]
        fun x ↦ ((∫ y : E, k (x - y) * h y : ℝ) : ℂ) := by
    filter_upwards [TauCeti.convolutionLp_ae_eq_convolution (F := ℂ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk (memLp_ofReal_complex hh)] with x hx
    rw [hx, convolution_lsmul_swap]
    have hfun : (fun y : E ↦ k (x - y) • (h y : ℂ)) =
        fun y : E ↦ Complex.ofRealCLM (k (x - y) * h y) := by
      ext y; simp [Complex.real_smul]
    rw [hfun]
    by_cases hreal : Integrable (fun y : E ↦ k (x - y) * h y) volume
    · exact Complex.ofRealCLM.integral_comp_comm hreal
    · have hnc : ¬ Integrable (fun y : E ↦ Complex.ofRealCLM (k (x - y) * h y)) volume :=
        fun hc ↦ hreal (by simpa using Complex.reCLM.integrable_comp hc)
      rw [integral_undef hreal, integral_undef hnc, Complex.ofReal_zero]
  have hKF_ae := hconv_ae k₁ hk₁ f hf
  have hKG_ae := hconv_ae k₂ hk₂ g hg
  have hinner := Lp.inner_fourier_eq KG KF
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : (∫ x : E, ⟪(KG : E → ℂ) x, (KF : E → ℂ) x⟫_ℂ).re =
      ∫ x : E, (∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) := by
    have hcongr : (fun x : E ↦ ⟪(KG : E → ℂ) x, (KF : E → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ (((∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) : ℝ) : ℂ) := by
      filter_upwards [hKF_ae, hKG_ae] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
    have hint_in : Integrable (fun x : E ↦ ⟪(KG : E → ℂ) x, (KF : E → ℂ) x⟫_ℂ) volume :=
      L2.integrable_inner KG KF
    rw [integral_congr_ae hcongr, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hint_in.congr hcongr)]
    exact integral_congr_ae (.of_forall fun x ↦ by simp)
  rw [← hL, ← hinner]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [fourier_convolutionLp_ae_eq hk₁ F, fourier_convolutionLp_ae_eq hk₂ G] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Elementary decay bound `4 π² ‖ξ‖² exp(-4 π t ‖ξ‖) ≤ t⁻²`. -/
private lemma four_pi_sq_norm_sq_exp_le {t : ℝ} (ht : 0 < t) (ξ : E) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) ≤ t⁻¹ ^ 2 := by
  have hexp : 2 * Real.pi * t * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) ≤ 1 := by
    have := Real.add_one_le_exp (2 * Real.pi * t * ‖ξ‖)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.pi * t * ‖ξ‖ ≤
      Real.exp (2 * Real.pi * t * ‖ξ‖)) (Real.exp_pos (-(2 * Real.pi * t * ‖ξ‖))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hsq := pow_le_pow_left₀ (by positivity) hexp 2
  rw [mul_pow, ← Real.exp_nat_mul] at hsq
  push_cast at hsq
  have hrew : (2 * Real.pi * t * ‖ξ‖) ^ 2 * Real.exp (2 * -(2 * Real.pi * t * ‖ξ‖)) =
      t ^ 2 * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) := by
    rw [show (2 : ℝ) * -(2 * Real.pi * t * ‖ξ‖) = -(4 * Real.pi * t * ‖ξ‖) by ring]; ring
  rw [hrew, show (1 : ℝ) ^ 2 = 1 by norm_num] at hsq
  rw [inv_pow, ← one_div, le_div_iff₀' (sq_pos_of_pos ht)]; linarith

/-- Fixed-height spatial Plancherel identity for `⟪∇_{x, t} P_t f, ∇_{x, t} P_t g⟫`. -/
private lemma integral_inner_gradient_poissonExtension_slice {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦
      ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))⟫_ℝ) volume ∧
    ∫ x : E, ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))⟫_ℝ =
    ∫ ξ : E, (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) *
      ((𝓕 ((memLp_ofReal_complex hf).toLp (fun x ↦ (f x : ℂ))) : Lp ℂ 2 volume) ξ *
        star ((𝓕 ((memLp_ofReal_complex hg).toLp (fun x ↦ (g x : ℂ))) : Lp ℂ 2 volume) ξ)).re := by
  have hf_tail := integrable_poisson_tail_of_memLp_two hf
  have hg_tail := integrable_poisson_tail_of_memLp_two hg
  set b := stdOrthonormalBasis ℝ E
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex hf).toLp (fun x ↦ (f x : ℂ))
  set G : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex hg).toLp (fun x ↦ (g x : ℂ))
  have hinner_pt (x : E) :
      ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))⟫_ℝ =
      (∑ j, (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * f y) *
          (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * g y)) +
        (∫ y : E, deriv (fun s ↦ poissonKernel s (x - y)) t * f y) *
          (∫ y : E, deriv (fun s ↦ poissonKernel s (x - y)) t * g y) := by
    set gf := ∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t))
    set gg := ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))
    have hprod_in : ⟪gf, gg⟫_ℝ = ⟪gf.fst, gg.fst⟫_ℝ + gf.snd * gg.snd := by
      rw [WithLp.prod_inner_apply]; simp [mul_comm]
    rw [hprod_in, ← b.sum_inner_mul_inner gf.fst gg.fst]
    have hsp (h : E → ℝ) (hh_m : AEStronglyMeasurable h volume)
        (hh_t : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |h y|) volume)
        (v : E) :
        ⟪(∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t))).fst, v⟫_ℝ =
          ∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) v * h y := by
      have h1 : ⟪∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t)),
          WithLp.toLp 2 (v, (0 : ℝ))⟫_ℝ =
          ⟪(∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t))).fst, v⟫_ℝ := by
        rw [WithLp.prod_inner_apply]; simp
      rw [← h1, inner_gradient_left]
      have hfd := hasFDerivAt_poissonExtension_spatial_of_tail hh_m hh_t x ht
      have hfd_tot : HasFDerivAt (toUpperHalfSpace (poissonExtension h))
          (fderiv ℝ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t)))
          (WithLp.toLp 2 (x, t)) :=
        (hasFDerivAt_poissonExtension_of_tail hh_m hh_t x ht).differentiableAt.hasFDerivAt
      have hcomp' := hfd_tot.comp x (hasFDerivAt_toLp_fst' x t)
      have hcomp := (hcomp'.congr_of_eventuallyEq
        (.of_forall fun _ ↦ toUpperHalfSpace_apply _ _)).unique hfd
      have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcomp
      change fderiv ℝ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t))
        (WithLp.toLp 2 (v, 0)) = _ at hv
      rw [hv, ContinuousLinearMap.integral_apply ?_ v]
      · exact integral_congr_ae (.of_forall fun y ↦ by simp [smul_apply, mul_comm])
      · exact ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip (inlLp' E)).integrable_comp
          (integrable_smul_fderiv_poissonKernel_of_tail hh_m hh_t x ht) |>.congr
            (.of_forall fun y ↦ by
              dsimp only; rw [map_smul]; congr 1
              have hdiff := (contDiffOn_poissonKernel.contDiffAt
                ((isOpen_upperHalfSpaceSet E).mem_nhds
                  (show WithLp.toLp 2 (x - y, t) ∈ _ from ht))).differentiableAt (by simp)
              exact (hdiff.hasFDerivAt.comp (x - y) (hasFDerivAt_toLp_fst' (x - y) t)).fderiv.symm)
    have htm (h : E → ℝ) (hh_m : AEStronglyMeasurable h volume)
        (hh_t : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |h y|) volume) :
        (∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t))).snd =
          ∫ y : E, deriv (fun s ↦ poissonKernel s (x - y)) t * h y := by
      have h1 : ⟪∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t)),
          WithLp.toLp 2 ((0 : E), (1 : ℝ))⟫_ℝ =
          (∇ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t))).snd := by
        rw [WithLp.prod_inner_apply]; simp
      rw [← h1, inner_gradient_left]
      have hfd_tot : HasFDerivAt (toUpperHalfSpace (poissonExtension h))
          (fderiv ℝ (toUpperHalfSpace (poissonExtension h)) (WithLp.toLp 2 (x, t)))
          (WithLp.toLp 2 (x, t)) :=
        (hasFDerivAt_poissonExtension_of_tail hh_m hh_t x ht).differentiableAt.hasFDerivAt
      have hcomp' := hfd_tot.comp_hasDerivAt t (hasDerivAt_toLp_snd' x t)
      exact (hcomp'.congr_of_eventuallyEq
        (.of_forall fun _ ↦ toUpperHalfSpace_apply _ _)).unique
        (hasDerivAt_poissonExtension_time_of_tail hh_m hh_t x ht)
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm gg.fst (b j)]
        dsimp only [gf, gg]
        rw [hsp f hf.aestronglyMeasurable hf_tail (b j),
          hsp g hg.aestronglyMeasurable hg_tail (b j)]
    · rw [htm f hf.aestronglyMeasurable hf_tail, htm g hg.aestronglyMeasurable hg_tail]
  have hsum_int (s : Finset (Fin (finrank ℝ E))) (H : Fin (finrank ℝ E) → E → ℝ)
      (hH : ∀ i ∈ s, Integrable (H i) volume) : Integrable (fun x ↦ ∑ i ∈ s, H i x) volume := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hH a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
  have hsum_integral (s : Finset (Fin (finrank ℝ E))) (H : Fin (finrank ℝ E) → E → ℝ)
      (hH : ∀ i ∈ s, Integrable (H i) volume) :
      ∫ x, ∑ i ∈ s, H i x = ∑ i ∈ s, ∫ x, H i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hH a (Finset.mem_insert_self a s))
        (hsum_int s H fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)]
  have hconv_prod_int (k : E → ℝ) (hk : Integrable k volume) :
      Integrable (fun x : E ↦ (∫ y : E, k (x - y) * f y) * (∫ y : E, k (x - y) * g y)) volume := by
    have hKF := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hk hf
    have hKG := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hk hg
    have hm1 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) * f y) 2 volume :=
      (Lp.memLp _).ae_eq (hKF.mono fun x hx ↦ by
        rw [hx, convolution_lsmul_swap]; simp [smul_eq_mul])
    have hm2 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) * g y) 2 volume :=
      (Lp.memLp _).ae_eq (hKG.mono fun x hx ↦ by
        rw [hx, convolution_lsmul_swap]; simp [smul_eq_mul])
    exact hm1.integrable_mul hm2
  have hsp_int (j) : Integrable (fun x : E ↦
      (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * f y) *
        (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * g y)) volume :=
    hconv_prod_int (fun z ↦ fderiv ℝ (fun y ↦ poissonKernel t y) z (b j))
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).integrable_comp
        (integrable_spatialFDeriv_poissonKernel ht))
  have htm_int := hconv_prod_int (fun z ↦ deriv (fun s ↦ poissonKernel s z) t)
    (integrable_timeDeriv_poissonKernel ht)
  refine ⟨?_, ?_⟩
  · simpa only [hinner_pt] using (hsum_int Finset.univ _ fun j _ ↦ hsp_int j).fun_add htm_int
  · simp_rw [hinner_pt]
    rw [integral_add (hsum_int Finset.univ _ fun j _ ↦ hsp_int j) htm_int,
      hsum_integral Finset.univ _ fun j _ ↦ hsp_int j]
    have hFG_norm : Integrable (fun ξ : E ↦
        ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖) volume :=
      (Lp.memLp (𝓕 F)).norm.integrable_mul (Lp.memLp (𝓕 G)).norm
    have hM_norm (ξ : E) : 2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) ≤ t⁻¹ := by
      have hexp : 2 * Real.pi * t * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) ≤ 1 := by
        have := Real.add_one_le_exp (2 * Real.pi * t * ‖ξ‖)
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.pi * t * ‖ξ‖ ≤
          Real.exp (2 * Real.pi * t * ‖ξ‖)) (Real.exp_pos (-(2 * Real.pi * t * ‖ξ‖))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      rw [← one_div, le_div_iff₀' ht]; linarith
    have hsp_eval (j) : ∫ x : E,
        (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * f y) *
          (∫ y : E, fderiv ℝ (fun z ↦ poissonKernel t z) (x - y) (b j) * g y) =
        ∫ ξ : E, (4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) *
          ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re := by
      have hk : Integrable (fun z : E ↦ fderiv ℝ (fun y ↦ poissonKernel t y) z (b j)) volume :=
        (ContinuousLinearMap.apply ℝ ℝ (b j)).integrable_comp
          (integrable_spatialFDeriv_poissonKernel ht)
      rw [integral_convolution_mul_convolution_eq hk hk hf hg]
      simp_rw [fourier_spatialFDeriv_poissonKernel ht (b j)]
      have hint_c : Integrable (fun ξ : E ↦
          (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) *
            (𝓕 F : Lp ℂ 2 volume) ξ) *
          star (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) *
            (𝓕 G : Lp ℂ 2 volume) ξ)) volume := by
        refine (hFG_norm.const_mul (t⁻¹ ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
        · have hcont : Continuous (fun ξ : E ↦
              (2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) :=
            ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
              (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul continuous_norm).neg)))
          exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
            ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).star)
        · have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
          set mξ : ℂ := (2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
            Real.exp (-(2 * Real.pi * t * ‖ξ‖))
          have hm_le : ‖mξ‖ ≤ t⁻¹ := by
            dsimp only [mξ]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hin : |⟪ξ, b j⟫_ℝ| ≤ ‖ξ‖ := by simpa [hbj] using abs_real_inner_le_norm ξ (b j)
            exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin (by positivity))
              (Real.exp_pos _).le)).trans (hM_norm ξ)
          have hnorm : ‖mξ * (𝓕 F : Lp ℂ 2 volume) ξ * star (mξ * (𝓕 G : Lp ℂ 2 volume) ξ)‖ =
              ‖mξ‖ * ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * (‖mξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖) := by
            rw [norm_mul (mξ * (𝓕 F : Lp ℂ 2 volume) ξ), norm_mul mξ, norm_star, norm_mul mξ]
          change ‖mξ * (𝓕 F : Lp ℂ 2 volume) ξ * star (mξ * (𝓕 G : Lp ℂ 2 volume) ξ)‖ ≤ _
          rw [hnorm]
          have hsq := pow_le_pow_left₀ (norm_nonneg mξ) hm_le 2
          rw [sq] at hsq
          nlinarith [mul_nonneg (norm_nonneg ((𝓕 F : Lp ℂ 2 volume) ξ))
            (norm_nonneg ((𝓕 G : Lp ℂ 2 volume) ξ))]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Complex.reCLM_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofNat]
      have hexp2 : Real.exp (-(2 * Real.pi * t * ‖ξ‖)) * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) =
          Real.exp (-(4 * Real.pi * t * ‖ξ‖)) := by rw [← Real.exp_add]; congr 1; ring
      have hterm : (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
            Real.exp (-(2 * Real.pi * t * ‖ξ‖))) * (𝓕 F : Lp ℂ 2 volume) ξ) *
          ((starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ) *
            (Real.exp (-(2 * Real.pi * t * ‖ξ‖)) * (⟪ξ, b j⟫_ℝ * (-Complex.I * (Real.pi * 2))))) =
          ((4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) *
            ((𝓕 F : Lp ℂ 2 volume) ξ * (starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ)) := by
        rw [← hexp2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hterm, Complex.re_ofReal_mul]
    have htm_eval : ∫ x : E,
        (∫ y : E, deriv (fun s ↦ poissonKernel s (x - y)) t * f y) *
          (∫ y : E, deriv (fun s ↦ poissonKernel s (x - y)) t * g y) =
        ∫ ξ : E, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) *
          ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re := by
      rw [integral_convolution_mul_convolution_eq (integrable_timeDeriv_poissonKernel ht)
        (integrable_timeDeriv_poissonKernel ht) hf hg]
      simp_rw [fourier_timeDeriv_poissonKernel ht]
      have hint_c : Integrable (fun ξ : E ↦
          (((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) *
            (𝓕 F : Lp ℂ 2 volume) ξ) *
          star (((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) *
            (𝓕 G : Lp ℂ 2 volume) ξ)) volume := by
        refine (hFG_norm.const_mul (t⁻¹ ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
        · have hcont : Continuous (fun ξ : E ↦
              ((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((continuous_const.mul continuous_norm).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg))
          exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
            ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).star)
        · have hm_le : ‖((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ)‖ ≤
              t⁻¹ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_nonneg (norm_nonneg ξ),
              abs_of_pos (Real.exp_pos _)]
            exact hM_norm ξ
          rw [norm_mul, norm_mul, norm_star, norm_mul]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hm_le 2
          rw [sq] at hsq
          nlinarith [mul_nonneg (norm_nonneg ((𝓕 F : Lp ℂ 2 volume) ξ))
            (norm_nonneg ((𝓕 G : Lp ℂ 2 volume) ξ))]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Complex.reCLM_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hexp2 : Real.exp (-(2 * Real.pi * t * ‖ξ‖)) * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) =
          Real.exp (-(4 * Real.pi * t * ‖ξ‖)) := by rw [← Real.exp_add]; congr 1; ring
      have hterm : (((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) *
            (𝓕 F : Lp ℂ 2 volume) ξ) *
          ((starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ) *
            ((-2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ)) =
          ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) : ℝ) : ℂ) *
            ((𝓕 F : Lp ℂ 2 volume) ξ * (starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ)) := by
        rw [← hexp2]; push_cast; ring
      rw [hterm, Complex.re_ofReal_mul]
    simp_rw [hsp_eval, htm_eval]
    have hint_sp (j) : Integrable (fun ξ : E ↦
        (4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) *
          ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re) volume := by
      refine (hFG_norm.const_mul (t⁻¹ ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
      · exact ((((continuous_const.mul ((continuous_inner.comp
            (continuous_id.prodMk continuous_const)).pow 2)).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_norm).neg)).aestronglyMeasurable).mul
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _).star)))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
        have hin : ⟪ξ, b j⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have := abs_real_inner_le_norm ξ (b j); rw [hbj, mul_one] at this
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have hle : 4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) ≤
            t⁻¹ ^ 2 :=
          (by have : 0 ≤ 4 * Real.pi ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) := by positivity
              nlinarith : _ ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))).trans
            (four_pi_sq_norm_sq_exp_le ht ξ)
        have hre : |((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re| ≤
            ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ := by
          calc _ ≤ ‖(𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)‖ :=
                Complex.abs_re_le_norm _
            _ = _ := by rw [norm_mul, norm_star]
        exact mul_le_mul hle hre (abs_nonneg _) (by positivity)
    have hint_tm : Integrable (fun ξ : E ↦
        (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) *
          ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re) volume := by
      refine (hFG_norm.const_mul (t⁻¹ ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
      · exact (((continuous_const.mul (continuous_norm.pow 2)).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_norm).neg)).aestronglyMeasurable.mul
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _).star)))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hre : |((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re| ≤
            ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ := by
          calc _ ≤ ‖(𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)‖ :=
                Complex.abs_re_le_norm _
            _ = _ := by rw [norm_mul, norm_star]
        exact mul_le_mul (four_pi_sq_norm_sq_exp_le ht ξ) hre (abs_nonneg _) (by positivity)
    rw [← hsum_integral Finset.univ _ fun j _ ↦ hint_sp j,
      ← integral_add (hsum_int Finset.univ _ fun j _ ↦ hint_sp j) hint_tm]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hsum_b : ∑ j, ⟪ξ, b j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      simpa only [real_inner_comm] using b.sum_sq_inner_right ξ
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_b]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_eight_pi_sq_mul_exp_Ioi {ξ : E} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t =
      (1 / 2 : ℝ) := by
  have hc : 0 < 4 * Real.pi * ‖ξ‖ := by positivity
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 4 * Real.pi * ‖ξ‖)
    (by norm_num) hc
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two, one_div] at hint
  have hrew : (fun t : ℝ ↦ (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t) =
      fun t ↦ (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (t * Real.exp (-(4 * Real.pi * ‖ξ‖ * t))) := by
    ext t; ring_nf
  rw [hrew, integral_const_mul, hint, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp; ring

/-- Product integrability of `totalGradNormSq (poissonExtension f) x t * t` on `E × (0, ∞)` for
`f ∈ L²(E, ℝ)`, together with the **exact Littlewood–Paley `L²` identity**. -/
theorem integrable_and_integral_totalGradNormSq_poissonExtension_mul [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : E × ℝ ↦ totalGradNormSq (poissonExtension f) p.1 p.2 * p.2)
        ((volume : Measure E).prod (volume.restrict (Ioi 0))) ∧
      ∫ x : E, ∫ t in Ioi (0 : ℝ), totalGradNormSq (poissonExtension f) x t * t =
        (1 / 2 : ℝ) * ∫ x : E, f x ^ 2 := by
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi 0))
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex hf).toLp (fun x ↦ (f x : ℂ))
  set FF : Lp ℂ 2 (volume : Measure E) := 𝓕 F
  have hf_tail := integrable_poisson_tail_of_memLp_two hf
  have hμ_eq : μ = (volume.prod volume).restrict (Set.univ ×ˢ Ioi 0) := by
    dsimp [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (fun p : E × ℝ ↦
      totalGradNormSq (poissonExtension f) p.1 p.2 * p.2) μ := by
    have hcont : ContinuousOn (fun p : E × ℝ ↦
        totalGradNormSq (poissonExtension f) p.1 p.2 * p.2) (Set.univ ×ˢ Ioi 0) :=
      (((isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf.aestronglyMeasurable
        hf_tail).gradient.continuousOn.norm.pow 2).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun (p : E × ℝ) (hp : p ∈ Set.univ ×ˢ Ioi (0 : ℝ)) ↦ hp.2).congr
        (fun p _ ↦ totalGradNormSq_eq_norm_gradient_sq _ p.1 p.2) |>.mul continuousOn_snd
    rw [hμ_eq]
    exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hnonneg : ∀ᵐ p ∂μ, 0 ≤ totalGradNormSq (poissonExtension f) p.1 p.2 * p.2 := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    exact mul_nonneg (totalGradNormSq_nonneg _ _ _) (le_of_lt hp.2)
  have hfourier_meas : AEStronglyMeasurable (fun p : E × ℝ ↦
      (8 * Real.pi ^ 2 * ‖p.1‖ ^ 2 * Real.exp (-(4 * Real.pi * p.2 * ‖p.1‖))) * p.2 *
        ‖(FF : E → ℂ) p.1‖ ^ 2) μ := by
    have hc : Continuous (fun p : E × ℝ ↦
        (8 * Real.pi ^ 2 * ‖p.1‖ ^ 2 * Real.exp (-(4 * Real.pi * p.2 * ‖p.1‖))) * p.2) :=
      (((continuous_const.mul (continuous_fst.norm.pow 2)).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).mul
          continuous_fst.norm).neg)).mul continuous_snd)
    exact hc.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable FF).norm.pow 2).comp_fst)
  have hplanch_sq : ∫ ξ : E, ‖(FF : E → ℂ) ξ‖ ^ 2 = ∫ x : E, f x ^ 2 := by
    have h1 := Lp.inner_fourier_eq F F
    rw [L2.inner_def, L2.inner_def] at h1
    have hL : (∫ ξ : E, ⟪(FF : E → ℂ) ξ, (FF : E → ℂ) ξ⟫_ℂ).re =
        ∫ ξ : E, ‖(FF : E → ℂ) ξ‖ ^ 2 := by
      have hc : (fun ξ : E ↦ ⟪(FF : E → ℂ) ξ, (FF : E → ℂ) ξ⟫_ℂ) =
          fun ξ ↦ Complex.ofRealCLM (‖(FF : E → ℂ) ξ‖ ^ 2) := by
        ext ξ
        rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofRealCLM_apply]
        push_cast; rfl
      rw [hc, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (Complex.ofRealCLM.integrable_comp (Lp.memLp FF).norm.integrable_sq)]
      exact integral_congr_ae (.of_forall fun _ ↦ rfl)
    have hR : (∫ x : E, ⟪(F : E → ℂ) x, (F : E → ℂ) x⟫_ℂ).re = ∫ x : E, f x ^ 2 := by
      have hc : (fun x : E ↦ ⟪(F : E → ℂ) x, (F : E → ℂ) x⟫_ℂ) =ᵐ[volume]
          fun x ↦ Complex.ofRealCLM (f x ^ 2) := by
        filter_upwards [(memLp_ofReal_complex hf).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj', Complex.norm_real, Real.norm_eq_abs,
          Complex.ofRealCLM_apply, ← Complex.ofReal_pow, sq_abs]
      rw [integral_congr_ae hc, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hf.integrable_sq)]
      exact integral_congr_ae (.of_forall fun _ ↦ rfl)
    rw [← hL, show FF = 𝓕 F from rfl, h1, hR]
  have hlint : ∫⁻ p : E × ℝ,
      ENNReal.ofReal (totalGradNormSq (poissonExtension f) p.1 p.2 * p.2) ∂μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : E, f x ^ 2) := by
    rw [lintegral_prod_symm _ hmeas.aemeasurable.ennreal_ofReal]
    have hslice_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        (∫⁻ x : E, ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t)) =
          ∫⁻ ξ : E, ENNReal.ofReal
            ((8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t *
              ‖(FF : E → ℂ) ξ‖ ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsp := integral_inner_gradient_poissonExtension_slice hf hf ht0
      have hL_int : Integrable (fun x : E ↦ totalGradNormSq (poissonExtension f) x t * t)
          volume := by
        refine (hsp.1.mul_const t).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq, totalGradNormSq_eq_norm_gradient_sq]
      have hR_int : Integrable (fun ξ : E ↦
          (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t *
            ‖(FF : E → ℂ) ξ‖ ^ 2) volume := by
        refine ((Lp.memLp FF).norm.integrable_sq.const_mul (2 * t⁻¹ ^ 2 * t)).mono' ?_
          (.of_forall fun ξ ↦ ?_)
        · exact (((continuous_const.mul (continuous_norm.pow 2)).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg)).mul
            continuous_const).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable FF).norm.pow 2)
        · rw [Real.norm_of_nonneg (by positivity)]
          have hle := four_pi_sq_norm_sq_exp_le ht0 ξ
          have h8 : 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖)) ≤
              2 * t⁻¹ ^ 2 := by linarith
          have h8t := mul_le_mul_of_nonneg_right h8 (le_of_lt ht0)
          exact mul_le_mul_of_nonneg_right h8t (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hL_int (.of_forall fun x ↦
          mul_nonneg (totalGradNormSq_nonneg _ _ _) (le_of_lt ht0)),
        ← ofReal_integral_eq_lintegral_ofReal hR_int (.of_forall fun ξ ↦ by positivity)]
      congr 1
      have hL_eq : ∫ x : E, totalGradNormSq (poissonExtension f) x t * t =
          (∫ x : E, ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
            ∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t))⟫_ℝ) * t := by
        rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [real_inner_self_eq_norm_sq, totalGradNormSq_eq_norm_gradient_sq])
      rw [hL_eq, hsp.2, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hre : ((FF : E → ℂ) ξ * star ((FF : E → ℂ) ξ)).re = ‖(FF : E → ℂ) ξ‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      change _ * ((FF : E → ℂ) ξ * star ((FF : E → ℂ) ξ)).re * t = _
      rw [hre]; ring
    rw [lintegral_congr_ae hslice_eq,
      ← lintegral_prod_symm _ hfourier_meas.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hfourier_meas.aemeasurable.ennreal_ofReal]
    have hξ_ae : ∀ᵐ ξ : E ∂volume,
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          ((8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t *
            ‖(FF : E → ℂ) ξ‖ ^ 2)) =
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖(FF : E → ℂ) ξ‖ ^ 2) := by
      have hzero : ({(0 : E)} : Set E)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : E)
      filter_upwards [hzero] with ξ hξ
      have hξne : ξ ≠ 0 := hξ
      have h1d_int : IntegrableOn (fun t : ℝ ↦
          (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t)
          (Ioi 0) volume := by
        set c : ℝ := 2 * Real.pi * ‖ξ‖
        have hc : 0 < c := by positivity
        have hexp_int : IntegrableOn (fun t : ℝ ↦ (4 * Real.pi * ‖ξ‖) * Real.exp (-c * t))
            (Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
        refine hexp_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
        · exact ((continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).mul continuous_const).neg)).mul
            continuous_id).aestronglyMeasurable
        · have ht0 : 0 < t := ht
          rw [Real.norm_of_nonneg (by positivity)]
          have hct : c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
          have h1 : c * t * Real.exp (-(2 * c * t)) ≤ Real.exp (-c * t) := by
            have := mul_le_mul_of_nonneg_right hct (Real.exp_pos (-(2 * c * t))).le
            refine this.trans_eq ?_
            rw [← Real.exp_add]; congr 1; ring
          have hrew1 : (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * t * ‖ξ‖))) * t =
              (4 * Real.pi * ‖ξ‖) * (c * t * Real.exp (-(2 * c * t))) := by
            rw [show -(4 * Real.pi * t * ‖ξ‖) = -(2 * c * t) by dsimp [c]; ring]
            dsimp [c]; ring
          rw [hrew1]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal (h1d_int.mul_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := ht; positivity),
        integral_mul_const, integral_eight_pi_sq_mul_exp_Ioi hξne]
    rw [lintegral_congr_ae hξ_ae, ← ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp FF).norm.integrable_sq.const_mul (1 / 2 : ℝ)) (.of_forall fun _ ↦ by positivity),
      integral_const_mul, hplanch_sq]
  have hint_prod : Integrable (fun p : E × ℝ ↦
      totalGradNormSq (poissonExtension f) p.1 p.2 * p.2) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_prod, ?_⟩
  rw [← integral_prod _ hint_prod]
  have heq := ofReal_integral_eq_lintegral_ofReal hint_prod hnonneg
  rw [hlint] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).mp heq

/-- Product integrability of `totalGradNormSq (poissonExtension f) x t * t` on `E × (0, ∞)`. -/
theorem integrable_totalGradNormSq_poissonExtension_mul [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : E × ℝ ↦ totalGradNormSq (poissonExtension f) p.1 p.2 * p.2)
      ((volume : Measure E).prod (volume.restrict (Ioi 0))) :=
  (integrable_and_integral_totalGradNormSq_poissonExtension_mul hf).1

/-- **Exact Littlewood–Paley `L²` identity for Poisson extensions**: for `[Nontrivial E]` and
`f ∈ L²(E, ℝ)`,
`∫_E ∫_{Ioi 0} totalGradNormSq (poissonExtension f) x t * t dt dx = (1 / 2) ∫_E f(x)^2 dx`. -/
theorem integral_totalGradNormSq_poissonExtension_mul [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    ∫ x : E, ∫ t in Ioi (0 : ℝ), totalGradNormSq (poissonExtension f) x t * t =
      (1 / 2 : ℝ) * ∫ x : E, f x ^ 2 :=
  (integrable_and_integral_totalGradNormSq_poissonExtension_mul hf).2

/-- **Polarized Littlewood–Paley `L²` identity for Poisson extensions**: for `[Nontrivial E]` and
`f, g ∈ L²(E, ℝ)`,
`∫_E ∫_{Ioi 0} ⟪∇_{x, t} P_t f(x), ∇_{x, t} P_t g(x)⟫ t dt dx = (1 / 2) ∫_E f(x) g(x) dx`. -/
theorem integral_inner_gradient_poissonExtension_mul [Nontrivial E] {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : E, ∫ t in Ioi (0 : ℝ),
        ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))⟫_ℝ * t =
      (1 / 2 : ℝ) * ∫ x : E, f x * g x := by
  have hadd := integral_totalGradNormSq_poissonExtension_mul (hf.add hg)
  have hsub := integral_totalGradNormSq_poissonExtension_mul (hf.sub hg)
  have hint_add := integrable_totalGradNormSq_poissonExtension_mul (hf.add hg)
  have hint_sub := integrable_totalGradNormSq_poissonExtension_mul (hf.sub hg)
  have hf_tail := integrable_poisson_tail_of_memLp_two hf
  have hg_tail := integrable_poisson_tail_of_memLp_two hg
  have hgrad_add (x : E) {t : ℝ} (ht : 0 < t) :
      ∇ (toUpperHalfSpace (poissonExtension (f + g))) (WithLp.toLp 2 (x, t)) =
        ∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)) +
          ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t)) := by
    have hev : toUpperHalfSpace (poissonExtension (f + g)) =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
        fun z ↦ toUpperHalfSpace (poissonExtension f) z +
          toUpperHalfSpace (poissonExtension g) z := by
      filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with z hz
      simp only [toUpperHalfSpace_apply, poissonExtension_def, Pi.add_apply, mul_add]
      exact integral_add
        (integrable_poissonKernel_mul_of_tail hf.aestronglyMeasurable hf_tail z.fst hz)
        (integrable_poissonKernel_mul_of_tail hg.aestronglyMeasurable hg_tail z.fst hz)
    have hdf := (hasFDerivAt_poissonExtension_of_tail
      hf.aestronglyMeasurable hf_tail x ht).differentiableAt
    have hdg := (hasFDerivAt_poissonExtension_of_tail
      hg.aestronglyMeasurable hg_tail x ht).differentiableAt
    rw [gradient, gradient, gradient, hev.fderiv_eq, fderiv_fun_add hdf hdg, map_add]
  have hgrad_sub (x : E) {t : ℝ} (ht : 0 < t) :
      ∇ (toUpperHalfSpace (poissonExtension (f - g))) (WithLp.toLp 2 (x, t)) =
        ∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)) -
          ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t)) := by
    have hev : toUpperHalfSpace (poissonExtension (f - g)) =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
        fun z ↦ toUpperHalfSpace (poissonExtension f) z -
          toUpperHalfSpace (poissonExtension g) z := by
      filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with z hz
      simp only [toUpperHalfSpace_apply, poissonExtension_def, Pi.sub_apply, mul_sub]
      exact integral_sub
        (integrable_poissonKernel_mul_of_tail hf.aestronglyMeasurable hf_tail z.fst hz)
        (integrable_poissonKernel_mul_of_tail hg.aestronglyMeasurable hg_tail z.fst hz)
    have hdf := (hasFDerivAt_poissonExtension_of_tail
      hf.aestronglyMeasurable hf_tail x ht).differentiableAt
    have hdg := (hasFDerivAt_poissonExtension_of_tail
      hg.aestronglyMeasurable hg_tail x ht).differentiableAt
    rw [gradient, gradient, gradient, hev.fderiv_eq, fderiv_fun_sub hdf hdg, map_sub]
  have hpol_pt (x : E) {t : ℝ} (ht : 0 < t) :
      ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (x, t))⟫_ℝ * t =
      (1 / 4 : ℝ) * (totalGradNormSq (poissonExtension (f + g)) x t * t -
        totalGradNormSq (poissonExtension (f - g)) x t * t) := by
    rw [totalGradNormSq_eq_norm_gradient_sq, totalGradNormSq_eq_norm_gradient_sq,
      hgrad_add x ht, hgrad_sub x ht, norm_add_sq_real, norm_sub_sq_real]; ring
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi 0))
  have hμ_eq : μ = (volume.prod volume).restrict (Set.univ ×ˢ Ioi 0) := by
    dsimp [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hpol_ae : (fun p : E × ℝ ↦
      ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (p.1, p.2)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2) =ᵐ[μ]
      fun p : E × ℝ ↦ (1 / 4 : ℝ) * (totalGradNormSq (poissonExtension (f + g)) p.1 p.2 * p.2 -
        totalGradNormSq (poissonExtension (f - g)) p.1 p.2 * p.2) := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    exact hpol_pt p.1 hp.2
  have hint_pol : Integrable (fun p : E × ℝ ↦
      ⟪∇ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (p.1, p.2)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2) μ :=
    ((hint_add.sub hint_sub).const_mul (1 / 4 : ℝ)).congr hpol_ae.symm
  rw [← integral_prod _ hint_pol, integral_congr_ae hpol_ae, integral_const_mul,
    integral_sub hint_add hint_sub, integral_prod _ hint_add, integral_prod _ hint_sub, hadd, hsub]
  have hfg : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (∫ x : E, (f + g) x ^ 2) -
      (1 / 2 : ℝ) * (∫ x : E, (f - g) x ^ 2)) = (1 / 2 : ℝ) * ∫ x : E, f x * g x := by
    rw [← mul_sub, ← integral_sub (hf.add hg).integrable_sq (hf.sub hg).integrable_sq]
    have h4 : (fun x : E ↦ (f + g) x ^ 2 - (f - g) x ^ 2) = fun x ↦ 4 * (f x * g x) := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [h4, integral_const_mul]; ring
  exact hfg

end LittlewoodPaley

/-! ### 2. Weighted Lusin area functional and Poisson gradient kernel estimates
(`\label{prop:uhc-lusin-kernel}`) -/

section LusinKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-nonnegative **weighted Lusin area functional** `\mathcal{A}_{2, α}(g)(z)` of a
boundary function `g : E → ℝ` (`\label{prop:uhc-lusin-kernel}`):
`eLusinAreaFunctional α g z =`
`(∫_{t > 0} ∫_{y ∈ ball z t} |t ∂_t P_t g(y)|² t^{2α - n - 1} dy dt)^{1/2}`. -/
def eLusinAreaFunctional (α : ℝ) (g : E → ℝ) (z : E) : ℝ≥0∞ :=
  (∫⁻ t in Ioi (0 : ℝ),
    ∫⁻ y in ball z t,
      ENNReal.ofReal ((t * deriv (fun τ : ℝ ↦ poissonExtension g y τ) t) ^ 2 *
        t ^ (2 * α - (finrank ℝ E : ℝ) - 1))) ^ (1 / 2 : ℝ)

/-- Real-valued **weighted Lusin area functional** `\mathcal{A}_{2, α}(g)(z)`. -/
def lusinAreaFunctional (α : ℝ) (g : E → ℝ) (z : E) : ℝ :=
  (eLusinAreaFunctional α g z).toReal

lemma eLusinAreaFunctional_def (α : ℝ) (g : E → ℝ) (z : E) :
    eLusinAreaFunctional α g z =
      (∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y in ball z t,
          ENNReal.ofReal ((t * deriv (fun τ : ℝ ↦ poissonExtension g y τ) t) ^ 2 *
            t ^ (2 * α - (finrank ℝ E : ℝ) - 1))) ^ (1 / 2 : ℝ) := rfl

lemma lusinAreaFunctional_def (α : ℝ) (g : E → ℝ) (z : E) :
    lusinAreaFunctional α g z = (eLusinAreaFunctional α g z).toReal := rfl

lemma lusinAreaFunctional_nonneg (α : ℝ) (g : E → ℝ) (z : E) :
    0 ≤ lusinAreaFunctional α g z := ENNReal.toReal_nonneg

/-- Poisson semigroup differentiation identity for any directional derivative
`Φ_s(x) = D_{x,s} P_s(x) v` of the Poisson kernel:
`poissonExtension Φ_s y t = D_{x,τ} P_{t + s}(y) v`. -/
private lemma poissonExtension_fderiv_poissonKernel_apply {s : ℝ} (hs : 0 < s)
    (v : WithLp 2 (E × ℝ)) (y : E) {t : ℝ} (ht : 0 < t) :
    poissonExtension (fun x : E ↦
        fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
          (WithLp.toLp 2 (x, s)) v) y t =
      fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
        (WithLp.toLp 2 (y, t + s)) v := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (y, s)
  have hsemigrp (z : WithLp 2 (E × ℝ)) (hz : 0 < z.snd) :
      ∫ w : E, poissonKernel t w * poissonKernel z.snd (z.fst - w) =
        poissonKernel (t + z.snd) z.fst := by
    have h1 := integral_poissonKernel_mul_poissonKernel ht hz z.fst
    rw [← integral_sub_left_eq_self (fun w ↦ poissonKernel t (z.fst - w) * poissonKernel z.snd w)
      volume z.fst] at h1
    simpa [sub_sub_cancel] using h1
  have hfd_int : HasFDerivAt
      (fun z : WithLp 2 (E × ℝ) ↦ ∫ w : E, poissonKernel t w * poissonKernel z.snd (z.fst - w))
      (∫ w : E, poissonKernel t w •
        fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
          (WithLp.toLp 2 (y - w, s))) z₀ := by
    have hball_uhs : ∀ z ∈ ball z₀ (s / 2), s / 2 < z.snd := fun z hz ↦ by
      have hlt : |z.snd - s| < s / 2 := by
        simpa [Real.norm_eq_abs, z₀] using
          (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt (mem_ball_iff_norm.mp hz)
      linarith [(abs_lt.mp hlt).1]
    have hfd_ker (z : WithLp 2 (E × ℝ)) (hz : 0 < z.snd) (w : E) :
        HasFDerivAt (fun a : WithLp 2 (E × ℝ) ↦ poissonKernel t w * poissonKernel a.snd (a.fst - w))
          (poissonKernel t w •
            fderiv ℝ (toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b))
              (WithLp.toLp 2 (z.fst - w, z.snd))) z := by
      set u : WithLp 2 (E × ℝ) := WithLp.toLp 2 (-w, (0 : ℝ))
      have hzu : z + u = WithLp.toLp 2 (z.fst - w, z.snd) :=
        withLp_ext_lp (by simp [u, sub_eq_add_neg]) (by simp [u])
      have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show 0 < (z + u).snd by simp [u, hz]))).differentiableAt (by simp)
      have h1 := (hdiff.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const u)).const_mul
        (poissonKernel t w)
      rw [ContinuousLinearMap.comp_id, hzu] at h1
      have hfun : (fun a : WithLp 2 (E × ℝ) ↦ poissonKernel t w * poissonKernel a.snd (a.fst - w)) =
          fun a ↦ poissonKernel t w *
            toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b) (a + u) := by
        ext a; simp [toUpperHalfSpace_apply, u, sub_eq_add_neg]
      rwa [hfun]
    have hcont_k : Continuous (fun w : E ↦
        fderiv ℝ (toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b))
          (WithLp.toLp 2 (y - w, s))) :=
      (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
        (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ hs
    have hint_z0 : Integrable (fun w : E ↦ poissonKernel t w * poissonKernel z₀.snd (z₀.fst - w))
        volume := by
      refine ((integrable_poissonKernel ht).mul_const
        (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * s ^ (-(finrank ℝ E : ℝ)))).mono'
        ((continuous_poissonKernel ht).mul ((continuous_poissonKernel hs).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable (.of_forall fun w ↦ ?_)
      dsimp only [z₀]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_pos ht w).le (poissonKernel_pos hs _).le)]
      exact mul_le_mul_of_nonneg_left (poissonKernel_le_onDiag hs (y - w))
        (poissonKernel_pos ht w).le
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z w ↦ poissonKernel t w * poissonKernel z.snd (z.fst - w))
      (F' := fun z w ↦ poissonKernel t w •
        fderiv ℝ (toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b))
          (WithLp.toLp 2 (z.fst - w, z.snd)))
      (ball_mem_nhds z₀ (half_pos hs))
      (eventually_of_mem (ball_mem_nhds z₀ (half_pos hs)) fun z hz ↦
        ((continuous_poissonKernel ht).mul ((continuous_poissonKernel
          ((half_pos hs).trans (hball_uhs z hz))).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
      hint_z0
      ((continuous_poissonKernel ht).aestronglyMeasurable.smul hcont_k.aestronglyMeasurable)
      (.of_forall fun w z hz ↦ by
        have hzs := (half_pos hs).trans (hball_uhs z hz)
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos ht w).le]
        have h1 : ‖fderiv ℝ (toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b))
            (WithLp.toLp 2 (z.fst - w, z.snd))‖ ≤ C₁ * (s / 2) ^ (-((finrank ℝ E : ℝ) + 1)) :=
          (hbd (z.fst - w) hzs).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos hs)
              (by linarith [hball_uhs z hz, norm_nonneg (z.fst - w)])
              (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) hC₁.le)
        exact (mul_le_mul_of_nonneg_left h1 (poissonKernel_pos ht w).le).trans_eq (by ring))
      ((integrable_poissonKernel ht).const_mul (C₁ * (s / 2) ^ (-((finrank ℝ E : ℝ) + 1))))
      (.of_forall fun w z hz ↦ hfd_ker z ((half_pos hs).trans (hball_uhs z hz)) w)
  have hfd_rhs : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel (t + z.snd) z.fst)
      (fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
        (WithLp.toLp 2 (y, t + s))) z₀ := by
    set u : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), t)
    have hzu : z₀ + u = WithLp.toLp 2 (y, t + s) :=
      withLp_ext_lp (by simp [z₀, u]) (by simp [z₀, u, add_comm])
    have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show 0 < (z₀ + u).snd by simp [z₀, u, add_pos hs ht]))).differentiableAt (by simp)
    have h1 := hdiff.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).add_const u)
    rw [ContinuousLinearMap.comp_id, hzu] at h1
    have hfun : (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel (t + z.snd) z.fst) =
        fun z ↦ toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a) (z + u) := by
      ext z; simp [toUpperHalfSpace_apply, u, add_comm]
    rwa [hfun]
  have hev : (fun z : WithLp 2 (E × ℝ) ↦
      ∫ w : E, poissonKernel t w * poissonKernel z.snd (z.fst - w)) =ᶠ[𝓝 z₀]
      fun z ↦ poissonKernel (t + z.snd) z.fst :=
    eventually_of_mem ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < z₀.snd from hs)) fun z hz ↦
      hsemigrp z hz
  have heq := (hfd_int.congr_of_eventuallyEq hev.symm).unique hfd_rhs
  have hv := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ ↦ L v) heq
  have hint_smul : Integrable (fun w : E ↦ poissonKernel t w •
      fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
        (WithLp.toLp 2 (y - w, s))) volume := by
    have hcont_k : Continuous (fun w : E ↦
        fderiv ℝ (toUpperHalfSpace (fun (b : E) (τ : ℝ) ↦ poissonKernel τ b))
          (WithLp.toLp 2 (y - w, s))) :=
      (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
        (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ hs
    refine ((integrable_poissonKernel ht).const_mul (C₁ * s ^ (-((finrank ℝ E : ℝ) + 1)))).mono'
      ((continuous_poissonKernel ht).aestronglyMeasurable.smul hcont_k.aestronglyMeasurable)
      (.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos ht w).le]
    have h1 := (hbd (y - w) hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs (by linarith [norm_nonneg (y - w)])
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) hC₁.le)
    exact (mul_le_mul_of_nonneg_left h1 (poissonKernel_pos ht w).le).trans_eq (by ring)
  rw [ContinuousLinearMap.integral_apply hint_smul v] at hv
  rw [← hv, poissonExtension_def,
    ← integral_sub_left_eq_self (fun w ↦ poissonKernel t (y - w) *
      fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
        (WithLp.toLp 2 (w, s)) v) volume y]
  exact integral_congr_ae (.of_forall fun w ↦ by simp [sub_sub_cancel])

/-- **Pointwise Lusin area kernel bound** (`\label{prop:uhc-lusin-kernel}`(i)): for `α ∈ (-1, 0]`,
there exists a positive constant `C` depending only on `E` and `α` such that for every `s > 0`,
every unit direction `v : WithLp 2 (E × ℝ)` (so `Φ_s(x) = D_{x, s} P_s(x) v` ranges over all
spatial and vertical derivatives of `P_s`), and every `z : E`,
`eLusinAreaFunctional α Φ_s z ≤ ENNReal.ofReal (C * ‖v‖ * (s + ‖z‖)^{α - n - 1})`. -/
theorem eLusinAreaFunctional_fderiv_poissonKernel_le {α : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ (v : WithLp 2 (E × ℝ)) (z : E),
      eLusinAreaFunctional α (fun x : E ↦
          fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
            (WithLp.toLp 2 (x, s)) v) z ≤
        ENNReal.ofReal (C * ‖v‖ * (s + ‖z‖) ^ (α - (finrank ℝ E : ℝ) - 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := E)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  -- Elementary 1D integral `∫_{Ioi 0} u^{1 + 2α} (1 + u)^{-2(n + 2)} du`.
  have h1d_int : IntegrableOn (fun u : ℝ ↦ u ^ (1 + 2 * α) * (1 + u) ^ (-(2 * (n + 2))))
      (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (1 + 2 * α)) (Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine hint1.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      · exact ((continuousOn_id.rpow_const fun (u : ℝ) (hu : u ∈ Ioc 0 1) ↦ Or.inl hu.1.ne').mul
          ((continuousOn_const.add continuousOn_id).rpow_const fun (u : ℝ) (hu : u ∈ Ioc 0 1) ↦
            Or.inl (show (0 : ℝ) < 1 + u by linarith [hu.1]).ne')).aestronglyMeasurable
          measurableSet_Ioc
      · have hu0 : 0 < u := hu.1
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + u) ^ (-(2 * (n + 2))) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) h1
    · have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α - 2 * n - 3)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]) one_pos
      refine hint2.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      · have hu0 : ∀ u ∈ Ioi (1 : ℝ), (0 : ℝ) < u := fun u hu ↦ lt_trans one_pos hu
        exact ((continuousOn_id.rpow_const fun (u : ℝ) (hu : u ∈ Ioi 1) ↦ Or.inl (hu0 u hu).ne').mul
          ((continuousOn_const.add continuousOn_id).rpow_const fun (u : ℝ) (hu : u ∈ Ioi 1) ↦
            Or.inl (show (0 : ℝ) < 1 + u by linarith [hu0 u hu]).ne')).aestronglyMeasurable
          measurableSet_Ioi
      · have hu0 : 0 < u := lt_trans one_pos hu
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : (1 + u) ^ (-(2 * (n + 2))) ≤ u ^ (-(2 * (n + 2))) :=
          Real.rpow_le_rpow_of_nonpos hu0 (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
        refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)).trans_eq ?_
        rw [← Real.rpow_add hu0]; congr 1; ring
  set J : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (1 + 2 * α) * (1 + u) ^ (-(2 * (n + 2)))
  have hJ_nonneg : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have hu0 : 0 < u := hu; positivity
  set C : ℝ := Real.sqrt (C₂ ^ 2 * 2 ^ (2 * (n + 2)) * vB * (J + 1))
  refine ⟨C, by positivity, fun {s} hs v z ↦ ?_⟩
  set R : ℝ := s + ‖z‖
  have hR : 0 < R := by positivity
  -- Identify `∂_t P_t Φ_s(y) = D² P_{t + s}(y) (0, 1) v`.
  have hdt_bound (y : E) {t : ℝ} (ht : 0 < t) :
      |deriv (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
          fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
            (WithLp.toLp 2 (x, s)) v) y τ) t| ≤
        C₂ * ‖v‖ * (‖y‖ + (t + s)) ^ (-(n + 2)) := by
    have hev : (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
        fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
          (WithLp.toLp 2 (x, s)) v) y τ) =ᶠ[𝓝 t]
        fun τ ↦ fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
          (WithLp.toLp 2 (y, τ + s)) v :=
      eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦
        poissonExtension_fderiv_poissonKernel_apply hs v y hτ
    rw [hev.deriv_eq]
    have hcd2 : DifferentiableAt ℝ
        (fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a)))
        (WithLp.toLp 2 (y, t + s)) := by
      have hcd := contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 (y, t + s) ∈ upperHalfSpaceSet E from add_pos ht hs))
      exact (hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (y, τ + s))
        (WithLp.toLp 2 ((0 : E), 1)) t := by
      have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (y, s)) t).fun_add
        ((inrLp' E).hasFDerivAt (x := t))).hasDerivAt
      rw [show (fun τ : ℝ ↦ WithLp.toLp 2 (y, s) + inrLp' E τ) =
          fun τ ↦ WithLp.toLp 2 (y, τ + s) from
        funext fun τ ↦ withLp_ext_lp (by simp [inrLp']) (by simp [inrLp', add_comm])] at h1
      simpa [inrLp'] using h1
    have hcomp := (hcd2.hasFDerivAt.comp_hasDerivAt t hpath).clm_apply (hasDerivAt_const t v)
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp.deriv, map_zero, add_zero]
    have h1 := ((fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a)))
      (WithLp.toLp 2 (y, t + s))) (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a)))
      (WithLp.toLp 2 (y, t + s))).le_opNorm (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
    rw [show ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 by simp, mul_one] at h2
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a)))
              (WithLp.toLp 2 (y, t + s))‖ * ‖v‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
      _ ≤ (C₂ * (‖y‖ + (t + s)) ^ (-(n + 2))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hbd₂ y (add_pos ht hs)) (norm_nonneg v)
      _ = _ := by ring
  have hlow (t : ℝ) (ht : 0 < t) (y : E) (hy : y ∈ ball z t) :
      (1 / 2 : ℝ) * (R + t) ≤ ‖y‖ + (t + s) := by
    have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by have := norm_le_norm_sub_add z y; linarith
    have hyz : ‖z - y‖ < t := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hy
    linarith [norm_nonneg y]
  have hinner_le (t : ℝ) (ht : 0 < t) :
      ∫⁻ y in ball z t,
        ENNReal.ofReal ((t * deriv (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
            fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
              (WithLp.toLp 2 (x, s)) v) y τ) t) ^ 2 * t ^ (2 * α - n - 1)) ≤
      ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB *
        (t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))))) := by
    have hpt (y : E) (hy : y ∈ ball z t) :
        ENNReal.ofReal ((t * deriv (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
            fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
              (WithLp.toLp 2 (x, s)) v) y τ) t) ^ 2 * t ^ (2 * α - n - 1)) ≤
        ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * (R + t) ^ (-(2 * (n + 2))) *
          t ^ (1 + 2 * α - n)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hdt_bound y ht
      have h2 : (‖y‖ + (t + s)) ^ (-(n + 2)) ≤ 2 ^ (n + 2) * (R + t) ^ (-(n + 2)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (hlow t ht y hy)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_neg]
      have h3 := pow_le_pow_left₀ (abs_nonneg _)
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) 2
      rw [sq_abs] at h3
      have h4 : (t * deriv (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
            fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
              (WithLp.toLp 2 (x, s)) v) y τ) t) ^ 2 ≤
          t ^ 2 * (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * (R + t) ^ (-(2 * (n + 2)))) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (sq_nonneg t)
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((R + t) ^ _) 2,
          ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
      have htpow : t ^ 2 * t ^ (2 * α - n - 1) = t ^ (1 + 2 * α - n) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
      exact (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht.le _)).trans_eq (by
        rw [← htpow]; ring)
    calc ∫⁻ y in ball z t, _
      _ ≤ ∫⁻ _ in ball z t,
            ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * (R + t) ^ (-(2 * (n + 2))) *
              t ^ (1 + 2 * α - n)) := setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * (R + t) ^ (-(2 * (n + 2))) *
            t ^ (1 + 2 * α - n)) * volume (ball z t) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB *
            (t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))))) := by
          have hvol : volume (ball z t) = ENNReal.ofReal (t ^ n * vB) := by
            rw [Measure.addHaar_ball_of_pos volume z ht, ENNReal.ofReal_mul (by positivity),
              show t ^ n = t ^ finrank ℝ E from Real.rpow_natCast t (finrank ℝ E),
              show ENNReal.ofReal vB = volume (ball (0 : E) 1) from by
                dsimp only [vB]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have htpow : t ^ (1 + 2 * α - n) * t ^ n = t ^ (1 + 2 * α) := by
            rw [← Real.rpow_add ht]; congr 1; ring
          calc _ = C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB *
                ((t ^ (1 + 2 * α - n) * t ^ n) * (R + t) ^ (-(2 * (n + 2)))) := by ring
            _ = _ := by rw [htpow]
  have houter : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB *
          (t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))))) =
      ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB * J * R ^ (2 * (α - n - 1))) := by
    have hrew (t : ℝ) (ht : 0 < t) :
        t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))) =
          R ^ (2 * α - 2 * n - 3) *
            ((R⁻¹ * t) ^ (1 + 2 * α) * (1 + R⁻¹ * t) ^ (-(2 * (n + 2)))) := by
      rw [show R + t = R * (1 + R⁻¹ * t) by field_simp,
        Real.mul_rpow hR.le (by positivity), Real.mul_rpow (inv_nonneg.mpr hR.le) ht.le,
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
      have hRexp : R ^ (2 * α - 2 * n - 3) * R ^ (-(1 + 2 * α)) = R ^ (-(2 * (n + 2))) := by
        rw [← Real.rpow_add hR]; congr 1; ring
      calc t ^ (1 + 2 * α) * (R ^ (-(2 * (n + 2))) * (1 + R⁻¹ * t) ^ (-(2 * (n + 2))))
        _ = (R ^ (2 * α - 2 * n - 3) * R ^ (-(1 + 2 * α))) *
              (t ^ (1 + 2 * α) * (1 + R⁻¹ * t) ^ (-(2 * (n + 2)))) := by rw [hRexp]; ring
        _ = _ := by ring
    have hcomp_int : IntegrableOn (fun t : ℝ ↦
        (R⁻¹ * t) ^ (1 + 2 * α) * (1 + R⁻¹ * t) ^ (-(2 * (n + 2)))) (Ioi 0) volume := by
      have hind := ((integrable_indicator_iff measurableSet_Ioi).mpr h1d_int).comp_smul
        (inv_ne_zero hR.ne')
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hind.congr (.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul, Set.indicator_apply, mem_Ioi]
      by_cases ht0 : 0 < t
      · simp [ht0, mul_pos (inv_pos.mpr hR) ht0]
      · have hneg : ¬ 0 < R⁻¹ * t :=
          fun h ↦ ht0 ((mul_pos_iff_of_pos_left (inv_pos.mpr hR)).mp h)
        simp [ht0, hneg]
    have hsc_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))))
        (Ioi 0) volume :=
      IntegrableOn.congr_fun (hcomp_int.const_mul (R ^ (2 * α - 2 * n - 3)))
        (fun t ht ↦ (hrew t ht).symm) measurableSet_Ioi
    have hsc_val : ∫ t in Ioi (0 : ℝ), t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2))) =
        R ^ (2 * (α - n - 1)) * J := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ u ^ (1 + 2 * α) * (1 + u) ^ (-(2 * (n + 2)))) (0 : ℝ) (inv_pos.mpr hR)
      simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
      rw [hsub, ← mul_assoc]
      congr 1
      conv_lhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR]; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hsc_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; positivity),
      integral_const_mul, hsc_val]
    congr 1; ring
  rw [eLusinAreaFunctional_def]
  calc (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in ball z t,
          ENNReal.ofReal ((t * deriv (fun τ : ℝ ↦ poissonExtension (fun x : E ↦
              fderiv ℝ (toUpperHalfSpace (fun (a : E) (σ : ℝ) ↦ poissonKernel σ a))
                (WithLp.toLp 2 (x, s)) v) y τ) t) ^ 2 * t ^ (2 * α - n - 1))) ^ (1 / 2 : ℝ)
    _ ≤ (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB *
          (t ^ (1 + 2 * α) * (R + t) ^ (-(2 * (n + 2)))))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hinner_le t ht)
          (by positivity)
    _ = (ENNReal.ofReal (C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB * J *
          R ^ (2 * (α - n - 1)))) ^ (1 / 2 : ℝ) := by rw [houter]
    _ ≤ (ENNReal.ofReal ((C * ‖v‖) ^ 2 * R ^ (2 * (α - n - 1)))) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        have hCsq : C ^ 2 = C₂ ^ 2 * 2 ^ (2 * (n + 2)) * vB * (J + 1) :=
          Real.sq_sqrt (by positivity)
        rw [mul_pow, hCsq]
        have hle : C₂ ^ 2 * ‖v‖ ^ 2 * 2 ^ (2 * (n + 2)) * vB * J ≤
            C₂ ^ 2 * 2 ^ (2 * (n + 2)) * vB * (J + 1) * ‖v‖ ^ 2 := by
          have : 0 ≤ C₂ ^ 2 * 2 ^ (2 * (n + 2)) * vB * ‖v‖ ^ 2 := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hR.le _)
    _ = ENNReal.ofReal (C * ‖v‖ * R ^ (α - n - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hR.le _),
          ← Real.rpow_natCast (C * ‖v‖) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hR.le]
        norm_num; ring_nf

/-- **Real-valued pointwise Lusin area kernel bound** (`\label{prop:uhc-lusin-kernel}`(i)). -/
theorem lusinAreaFunctional_fderiv_poissonKernel_le {α : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ (v : WithLp 2 (E × ℝ)) (z : E),
      lusinAreaFunctional α (fun x : E ↦
          fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
            (WithLp.toLp 2 (x, s)) v) z ≤
        C * ‖v‖ * (s + ‖z‖) ^ (α - (finrank ℝ E : ℝ) - 1) := by
  obtain ⟨C, hC, hbd⟩ := eLusinAreaFunctional_fderiv_poissonKernel_le (E := E) hα_gt hα_le
  refine ⟨C, hC, fun {s} hs v z ↦ ?_⟩
  rw [lusinAreaFunctional_def]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd hs v z))
    ENNReal.ofReal_ne_top).mpr (hbd hs v z) |>.trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **`L¹` Lusin area kernel bound** (`\label{prop:uhc-lusin-kernel}`(ii)): for any `α ∈ (-1, 0]`,
there exists `C > 0` depending only on `E` and `α` such that for every `s > 0` and
`v : WithLp 2 (E × ℝ)`,
`∫⁻ z : E, eLusinAreaFunctional α (D_{x,s} P_s · v) z ≤ ENNReal.ofReal (C * ‖v‖ * s ^ (α - 1))`. -/
theorem lintegral_eLusinAreaFunctional_fderiv_poissonKernel_le {α : ℝ} (hα_gt : -1 < α)
    (hα_le : α ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ v : WithLp 2 (E × ℝ),
      ∫⁻ z : E, eLusinAreaFunctional α (fun x : E ↦
          fderiv ℝ (toUpperHalfSpace (fun (a : E) (τ : ℝ) ↦ poissonKernel τ a))
            (WithLp.toLp 2 (x, s)) v) z ≤
        ENNReal.ofReal (C * ‖v‖ * s ^ (α - 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀, hbd⟩ := eLusinAreaFunctional_fderiv_poissonKernel_le (E := E) hα_gt hα_le
  have hint_base : Integrable (fun z : E ↦ (1 + ‖z‖) ^ (α - n - 1)) volume := by
    have hjp : Integrable (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-(n + 1 - α) / 2)) volume := by
      simpa only [one_pow] using TauCeti.integrable_rpow_neg_sq_add_norm_sq
        (volume : Measure E) one_ne_zero (show n < n + 1 - α by linarith)
    refine hjp.mono' ((continuous_const.add continuous_norm).rpow_const fun z ↦
      Or.inl (show (0 : ℝ) < 1 + ‖z‖ by positivity).ne').aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      show (1 + ‖z‖) ^ (α - n - 1) = ((1 + ‖z‖) ^ 2) ^ (-(n + 1 - α) / 2) by
        rw [← Real.rpow_natCast (1 + ‖z‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg z])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  set I₀ : ℝ := ∫ z : E, (1 + ‖z‖) ^ (α - n - 1)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨C₀ * (I₀ + 1), by positivity, fun {s} hs v ↦ ?_⟩
  have hsc_val : ∫ z : E, (s + ‖z‖) ^ (α - n - 1) = s ^ (α - 1) * I₀ := by
    have hrew : (fun z : E ↦ (s + ‖z‖) ^ (α - n - 1)) =
        fun z ↦ s ^ (α - n - 1) * (1 + ‖s⁻¹ • z‖) ^ (α - n - 1) := by
      ext z
      rw [show s + ‖z‖ = s * (1 + ‖s⁻¹ • z‖) by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]; field_simp,
        Real.mul_rpow hs.le (by positivity)]
    rw [hrew, integral_const_mul,
      Measure.integral_comp_smul volume (fun z : E ↦ (1 + ‖z‖) ^ (α - n - 1)) s⁻¹,
      inv_pow, inv_inv, abs_of_pos (pow_pos hs _), smul_eq_mul, ← Real.rpow_natCast s]
    have hexp : s ^ (α - n - 1) * s ^ n = s ^ (α - 1) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    calc s ^ (α - n - 1) * (s ^ n * I₀) = (s ^ (α - n - 1) * s ^ n) * I₀ := by ring
      _ = s ^ (α - 1) * I₀ := by rw [hexp]
  have hsc_int : Integrable (fun z : E ↦ C₀ * ‖v‖ * (s + ‖z‖) ^ (α - n - 1)) volume := by
    have hrew : (fun z : E ↦ C₀ * ‖v‖ * (s + ‖z‖) ^ (α - n - 1)) =
        fun z ↦ (C₀ * ‖v‖ * s ^ (α - n - 1)) * (1 + ‖s⁻¹ • z‖) ^ (α - n - 1) := by
      ext z
      rw [show s + ‖z‖ = s * (1 + ‖s⁻¹ • z‖) by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]; field_simp,
        Real.mul_rpow hs.le (by positivity)]; ring
    rw [hrew]
    exact (hint_base.comp_smul (inv_ne_zero hs.ne')).const_mul _
  calc ∫⁻ z : E, eLusinAreaFunctional α _ z
    _ ≤ ∫⁻ z : E, ENNReal.ofReal (C₀ * ‖v‖ * (s + ‖z‖) ^ (α - n - 1)) :=
        lintegral_mono fun z ↦ hbd hs v z
    _ = ENNReal.ofReal (∫ z : E, C₀ * ‖v‖ * (s + ‖z‖) ^ (α - n - 1)) :=
        (ofReal_integral_eq_lintegral_ofReal hsc_int (.of_forall fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (C₀ * ‖v‖ * I₀ * s ^ (α - 1)) := by
        rw [integral_const_mul, hsc_val]; congr 1; ring
    _ ≤ ENNReal.ofReal (C₀ * (I₀ + 1) * ‖v‖ * s ^ (α - 1)) :=
        ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ C₀ * ‖v‖ * s ^ (α - 1) := by positivity
          nlinarith)

end LusinKernel

end MeasureTheory
