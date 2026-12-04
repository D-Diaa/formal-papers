module

public import PaperLib.Analysis.VortexFilament.HasimotoAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Similar Hasimoto Profiles and Binormal Flow Corners

Global existence and uniqueness of the self-similar Hasimoto orthonormal frame $(P_a, Q_a)$ for
every curvature parameter $a \in \mathbb{R}$ via Picard–Lindelöf theory, conservation of orientation
and parity symmetries, two-sided asymptotic corner limits $(A_a^\pm, B_a^\pm)$, the integrated
self-similar vortex filament $\chi_a(t, x)$ solving the Da Rios binormal flow
$\chi_t = \chi_x \wedge \chi_{xx}$ for $t \neq 0$ and converging to the polygonal corner
$\chi_a(0, x) = x A_a^{\mathrm{sgn}(x)}$ as $t \to 0^+$, together with low-frequency perturbation
sharpness counterexamples.

## Main declarations

- **Self-similar NLS calculus and sharpness**:
  `VortexFilament.normSq_selfSimilarNLS`, `VortexFilament.hasDerivAt_selfSimilarNLS_x`,
  `VortexFilament.hasDerivAt_deriv_selfSimilarNLS_x`, `VortexFilament.hasDerivAt_selfSimilarNLS_t`,
  `VortexFilament.linearSchrodinger_selfSimilarNLS`,
  `VortexFilament.satisfiesSelfSimilarGaugeNLS_selfSimilarNLS`,
  `VortexFilament.exists_memLp_two_not_memSpaceX`,
  `VortexFilament.not_satisfiesHasimotoSpaceSystem_const_one`.
- **Global self-similar Hasimoto frame $(P_a, Q_a)$**:
  `VortexFilament.selfSimilarP`, `VortexFilament.selfSimilarQ`, `VortexFilament.selfSimilarP_zero`,
  `VortexFilament.selfSimilarQ_zero`, `VortexFilament.hasDerivAt_selfSimilarP`,
  `VortexFilament.hasDerivAt_selfSimilarQ`,
  `VortexFilament.satisfiesHasimotoSpaceSystem_selfSimilarP_Q`,
  `VortexFilament.selfSimilarPQ_unique`, `VortexFilament.isOrientedOrthonormalFrame_selfSimilarP_Q`,
  `VortexFilament.selfSimilarP_zero_param`, `VortexFilament.selfSimilarQ_zero_param`.
- **Corner limits, spacetime frame, and binormal flow curve**:
  `VortexFilament.selfSimilarAsymptoticTangentPlus`,
  `VortexFilament.selfSimilarAsymptoticTangentMinus`,
  `VortexFilament.selfSimilarAsymptoticNormalPlus`,
  `VortexFilament.selfSimilarAsymptoticNormalMinus`, `VortexFilament.selfSimilarFrameT`,
  `VortexFilament.selfSimilarFrameN`, `VortexFilament.selfSimilarModulatedTrace`,
  `VortexFilament.selfSimilarCornerCurve`,
  `VortexFilament.not_differentiableAt_selfSimilarCornerCurve_zero`,
  `VortexFilament.selfSimilarProfileG`, `VortexFilament.selfSimilarCurve`,
  `VortexFilament.isArclengthParametrized_selfSimilarCurve_of_pos`,
  `VortexFilament.satisfiesBinormalFlow_selfSimilarCurve_of_pos`,
  `VortexFilament.tendsto_selfSimilarCurve_zero_right`.
-/

@[expose] public section

namespace VortexFilament

/-! ### 1. Self-Similar NLS Calculus and Perturbation Sharpness -/

section SelfSimilarNLSAndSharpness

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform

private lemma normSq_cexp_I_mul_ofReal (θ : ℝ) : Complex.normSq (cexp (I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- For $t > 0$, $|\psi_a(t, x)|^2 = a^2 / t$. -/
theorem normSq_selfSimilarNLS {a t : ℝ} (ht : 0 < t) (x : ℝ) :
    Complex.normSq (selfSimilarNLS a t x) = a ^ 2 / t := by
  rw [selfSimilarNLS_def]
  have hph : I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))) = I * ((x ^ 2 / (4 * t) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hph, map_mul, map_div₀, normSq_cexp_I_mul_ofReal, Complex.normSq_ofReal,
    Complex.normSq_ofReal, ← sq, ← sq, Real.sq_sqrt ht.le, mul_one_div]

/-- First spatial derivative $\partial_x \psi_a(t, x) = \frac{i x}{2 t} \psi_a(t, x)$. -/
theorem hasDerivAt_selfSimilarNLS_x (a t x : ℝ) :
    HasDerivAt (selfSimilarNLS a t)
      ((I * (x : ℂ) / (2 * (t : ℂ))) * selfSimilarNLS a t x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    convert (HasDerivAt.ofReal_comp (hasDerivAt_id' x)).fun_pow 2 using 1; push_cast; ring
  have hph : HasDerivAt (fun y : ℝ ↦ I * ((y : ℂ) ^ 2 / (4 * (t : ℂ))))
      (I * (x : ℂ) / (2 * (t : ℂ))) x := by
    convert (h1.div_const (4 * (t : ℂ))).const_mul I using 1; ring
  rw [show selfSimilarNLS a t = fun y : ℝ ↦
      (a : ℂ) * (cexp (I * ((y : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) from
    funext (selfSimilarNLS_def a t)]
  convert (hph.cexp.div_const (Real.sqrt t : ℂ)).const_mul (a : ℂ) using 1; ring

/-- Second spatial derivative $\partial_x^2 \psi_a(t, x) =
(\frac{i}{2 t} - \frac{x^2}{4 t^2}) \psi_a(t, x)$. -/
theorem hasDerivAt_deriv_selfSimilarNLS_x (a t x : ℝ) :
    HasDerivAt (deriv (selfSimilarNLS a t))
      ((I / (2 * (t : ℂ)) - (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x) x := by
  rw [show deriv (selfSimilarNLS a t) =
      fun y : ℝ ↦ (I * (y : ℂ) / (2 * (t : ℂ))) * selfSimilarNLS a t y from
    funext fun y ↦ (hasDerivAt_selfSimilarNLS_x a t y).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ I * (y : ℂ) / (2 * (t : ℂ))) (I / (2 * (t : ℂ))) x := by
    simpa [mul_one] using
      ((HasDerivAt.ofReal_comp (hasDerivAt_id' x)).const_mul I).div_const (2 * (t : ℂ))
  convert hlin.fun_mul (hasDerivAt_selfSimilarNLS_x a t x) using 1
  calc (I / (2 * (t : ℂ)) - (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x
      = (I / (2 * (t : ℂ)) + (I * I) * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) *
          selfSimilarNLS a t x := by rw [Complex.I_mul_I]; ring
    _ = _ := by ring

/-- Time derivative $\partial_t \psi_a(t, x) =
(-\frac{i x^2}{4 t^2} - \frac{1}{2 t}) \psi_a(t, x)$ for $t > 0$. -/
theorem hasDerivAt_selfSimilarNLS_t (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ selfSimilarNLS a s x)
      ((-I * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2) - 1 / (2 * (t : ℂ))) *
        selfSimilarNLS a t x) t := by
  have h4t : 4 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht.ne')
  have h4s : HasDerivAt (fun s : ℝ ↦ 4 * (s : ℂ)) 4 t := by
    simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id' t)).const_mul (4 : ℂ)
  have hph : HasDerivAt (fun s : ℝ ↦ I * ((x : ℂ) ^ 2 / (4 * (s : ℂ))))
      (-I * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) t := by
    rw [show (fun s : ℝ ↦ I * ((x : ℂ) ^ 2 / (4 * (s : ℂ)))) =
      fun s : ℝ ↦ (I * (x : ℂ) ^ 2) / (4 * (s : ℂ)) by ext s; ring]
    convert (hasDerivAt_const t (I * (x : ℂ) ^ 2)).fun_div h4s h4t using 1; ring
  have hsqrt_ne : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ))
      (((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) t :=
    HasDerivAt.ofReal_comp (Real.hasDerivAt_sqrt ht.ne')
  simp_rw [selfSimilarNLS_def]
  convert (hph.cexp.fun_div hsqrt hsqrt_ne).const_mul (a : ℂ) using 1
  have hsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by norm_cast; exact Real.sq_sqrt ht.le
  push_cast
  calc (-I * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2) - 1 / (2 * (t : ℂ))) *
        ((a : ℂ) * (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)))
      = (-I * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2) - 1 / (2 * (Real.sqrt t : ℂ) ^ 2)) *
          ((a : ℂ) * (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ))) := by
        rw [hsq]
    _ = _ := by field_simp [hsqrt_ne]

/-- Free Schrödinger identity $i \partial_t \psi_a + \partial_x^2 \psi_a = 0$ for $t > 0$. -/
theorem linearSchrodinger_selfSimilarNLS (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    I * deriv (fun s ↦ selfSimilarNLS a s x) t + deriv (deriv (selfSimilarNLS a t)) x = 0 := by
  rw [(hasDerivAt_selfSimilarNLS_t a ht x).deriv, (hasDerivAt_deriv_selfSimilarNLS_x a t x).deriv]
  calc I * ((-I * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2) - 1 / (2 * (t : ℂ))) * selfSimilarNLS a t x) +
        (I / (2 * (t : ℂ)) - (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x
      = ((-(I * I) - 1) * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

/-- For all $t > 0$, $x \in \mathbb{R}$, and $\sigma, a \in \mathbb{R}$, $\psi_a$ solves the
self-similar gauge-modulated cubic NLS equation. -/
theorem satisfiesSelfSimilarGaugeNLS_selfSimilarNLS (σ a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SatisfiesSelfSimilarGaugeNLS σ a (selfSimilarNLS a) t x := by
  refine ⟨ht.ne', (hasDerivAt_selfSimilarNLS_t a ht x).differentiableAt,
    (hasDerivAt_selfSimilarNLS_x a t x).differentiableAt,
    (hasDerivAt_deriv_selfSimilarNLS_x a t x).differentiableAt, ?_⟩
  rw [selfSimilarGaugeNLSResidual_def, normSq_selfSimilarNLS ht x, sub_self, mul_zero, zero_div,
    ofReal_zero, zero_mul, add_zero]
  exact linearSchrodinger_selfSimilarNLS a ht x

/-- Sharpness counterexample: there exists $f \in L^2(\mathbb{R})$ with $f \notin X^{1/8}$,
witnessed by $\mathcal{F}^{-1}(\mathbf{1}_{[-1, 1]}(\xi) |\xi|^{-3/8})$. -/
theorem exists_memLp_two_not_memSpaceX :
    ∃ f : ℝ → ℂ, MemLp f 2 volume ∧ ¬MemSpaceX (1 / 8) f := by
  let g : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun ξ ↦ ((|ξ| ^ (-(3 / 8 : ℝ)) : ℝ) : ℂ))
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.pow_const _)).indicator measurableSet_Icc
  have hg_sq_eq : (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun ξ : ℝ ↦ |ξ| ^ (-(3 / 4 : ℝ))) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg ξ)]; norm_num
    · simp [g, Set.indicator_of_notMem hξ]
  have hint_pos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(3 / 4 : ℝ))) (Set.Icc 0 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4 : ℝ))
      (by norm_num)).1.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos hξ.1]) measurableSet_Ioc
  have hint_neg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-(3 / 4 : ℝ))) (Set.Icc (-1) 0) volume := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_pos
    rw [show Neg.neg ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hcomp
    exact hcomp.congr_fun (fun ξ _ ↦ by simp [abs_neg]) measurableSet_Icc
  have hg : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable, hg_sq_eq,
      integrable_indicator_iff measurableSet_Icc,
      show Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Icc 0 1 from
        (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    exact hint_neg.union hint_pos
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hg.toLp g)
  refine ⟨(F : ℝ → ℂ), Lp.memLp F, ?_⟩
  rintro ⟨hf, hne⟩
  have hf_toLp : hf.toLp (F : ℝ → ℂ) = F := Lp.ext hf.coeFn_toLp
  have hae : (fun ξ : ℝ ↦ pdeFourierL2 (hf.toLp (F : ℝ → ℂ)) ξ) =ᵐ[volume]
      fun ξ ↦ g (ξ / (2 * Real.pi)) := by
    have h1 : ((𝓕 (hf.toLp (F : ℝ → ℂ)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        g := by
      rw [hf_toLp, FourierTransform.fourier_fourierInv_eq (hg.toLp g)]; exact hg.coeFn_toLp
    simpa [Function.comp_def, pdeFourierL2_def] using
      quasiMeasurePreserving_div_two_pi.ae_eq_comp h1
  set S : Set ℝ := {ξ : ℝ | ξ ^ 2 ≤ 1}
  set M : ℝ≥0∞ := weightedLowFreqFourierL2 (1 / 8) (hf.toLp (F : ℝ → ℂ))
  have hcomb : ∀ᵐ ξ ∂volume.restrict S,
      ‖((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) * g (ξ / (2 * Real.pi))‖ₑ ≤ M := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) * g (ξ / (2 * Real.pi)))
        (volume.restrict S) :=
      ((Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.pow_const _)).mul
        (hg_meas.comp (measurable_id.div_const _))).aestronglyMeasurable
    have hae_prod : (fun ξ : ℝ ↦ ((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) *
          pdeFourierL2 (hf.toLp (F : ℝ → ℂ)) ξ) =ᵐ[volume.restrict S]
        fun ξ ↦ ((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) * g (ξ / (2 * Real.pi)) := by
      filter_upwards [ae_restrict_of_ae hae] with ξ hξ; simp only [hξ]
    rw [show M = eLpNormEssSup _ (volume.restrict S) by
      dsimp only [M]
      rw [weightedLowFreqFourierL2_def, eLpNorm_congr_ae hae_prod, eLpNorm_exponent_top hmeas]]
    exact ae_le_eLpNormEssSup
  set B : ℝ := M.toReal + 1
  have hB_pos : 0 < B := by positivity
  have hM_lt : M < ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hne]; exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by linarith)
  set δ : ℝ := min 1 ((B + 1) ^ (-(8 : ℝ)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  have hsub : Set.Ioo 0 δ ⊆ S := fun ξ hξ ↦ by
    change ξ ^ 2 ≤ 1; nlinarith [hξ.1, lt_of_lt_of_le hξ.2 (min_le_left _ _)]
  have hmeas_pos : volume.restrict S (Set.Ioo 0 δ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo,
      sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := Set.not_subset.mp fun h ↦
    hmeas_pos (measure_mono_null h (ae_iff.mp hcomb))
  have hξ_pos : 0 < ξ := hξ_mem.1
  have hξ_lt1 : ξ < 1 := lt_of_lt_of_le hξ_mem.2 (min_le_left _ _)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hdiv_mem : ξ / (2 * Real.pi) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hξ_pos h2pi_pos],
      (div_le_one h2pi_pos).mpr (by linarith [Real.two_le_pi])⟩
  have hnorm_ge : B < ‖((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) * g (ξ / (2 * Real.pi))‖ := by
    simp only [g, Set.indicator_of_mem hdiv_mem, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hξ_pos, abs_of_pos (div_pos hξ_pos h2pi_pos),
      abs_of_nonneg (Real.rpow_nonneg hξ_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg (div_pos hξ_pos h2pi_pos).le _)]
    rw [show ξ ^ (2 * (1 / 8 : ℝ)) * (ξ / (2 * Real.pi)) ^ (-(3 / 8 : ℝ)) =
        (2 * Real.pi) ^ (3 / 8 : ℝ) * ξ ^ (-(1 / 8 : ℝ)) by
      rw [Real.div_rpow hξ_pos.le h2pi_pos.le, ← mul_div_assoc, ← Real.rpow_add hξ_pos,
        div_eq_mul_inv, ← Real.rpow_neg h2pi_pos.le]; norm_num; ring]
    have hpow_gt : B + 1 < ξ ^ (-(1 / 8 : ℝ)) := by
      have h1 := Real.rpow_lt_rpow_of_neg hξ_pos
        (lt_of_lt_of_le hξ_mem.2 (min_le_right _ _)) (by norm_num : (-(1 / 8 : ℝ)) < 0)
      rwa [← Real.rpow_mul (by linarith), show -(8 : ℝ) * -(1 / 8 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
    have hpi_ge1 : 1 ≤ (2 * Real.pi) ^ (3 / 8 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num)
    have hmul := le_mul_of_one_le_left (Real.rpow_nonneg hξ_pos.le (-(1 / 8 : ℝ))) hpi_ge1
    linarith
  have hen_gt : ENNReal.ofReal B <
      ‖((|ξ| ^ (2 * (1 / 8 : ℝ)) : ℝ) : ℂ) * g (ξ / (2 * Real.pi))‖ₑ := by
    rw [← ofReal_norm]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hB_pos hnorm_ge)).mpr hnorm_ge
  exact not_lt_of_ge (not_not.mp hξ_le) (lt_trans hM_lt hen_gt)

/-- Sharpness counterexample: the constant standard frame fails `SatisfiesHasimotoSpaceSystem`
when the curvature $\psi \equiv 1$ is nonzero. -/
theorem not_satisfiesHasimotoSpaceSystem_const_one :
    ¬SatisfiesHasimotoSpaceSystem (fun _ ↦ 1) (fun _ ↦ stdTangentVec)
      (fun _ ↦ stdComplexOrthonormalPair) 0 := by
  rintro ⟨_, hN⟩
  have h0 := congr_fun (hN.unique (hasDerivAt_const 0 stdComplexOrthonormalPair)) 0
  rw [normalSpaceRHS_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply] at h0
  have hstd0 : stdTangentVec 0 = 1 := rfl
  simp [hstd0] at h0

end SelfSimilarNLSAndSharpness

/-! ### 2. Global Picard–Lindelöf Construction of `(selfSimilarP, selfSimilarQ)` -/

section SelfSimilarFrameODE

open Complex Filter Matrix Metric Set Topology
open scoped NNReal

private abbrev FrameState := (Fin 3 → ℝ) × (Fin 3 → ℂ)

private noncomputable def selfSimilarVF (a s : ℝ) (y : FrameState) : FrameState :=
  (tangentSpaceRHS (selfSimilarNLS a 1 s) y.2, normalSpaceRHS (selfSimilarNLS a 1 s) y.1)

private lemma selfSimilarNLS_one_eq (a s : ℝ) :
    selfSimilarNLS a 1 s = (a : ℂ) * cexp (I * ((s : ℂ) ^ 2 / 4)) := by
  rw [selfSimilarNLS_def]; simp

private lemma norm_selfSimilarNLS_one (a s : ℝ) : ‖selfSimilarNLS a 1 s‖ = |a| := by
  rw [selfSimilarNLS_one_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show I * ((s : ℂ) ^ 2 / 4) = ((s ^ 2 / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_selfSimilarVF_le (a s : ℝ) (y : FrameState) :
    ‖selfSimilarVF a s y‖ ≤ |a| * ‖y‖ := by
  have hψ : ‖selfSimilarNLS a 1 s‖ = |a| := norm_selfSimilarNLS_one a s
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_,
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  · have h1 : ‖(selfSimilarVF a s y).1 i‖ ≤ |a| * ‖y.2 i‖ := by
      dsimp only [selfSimilarVF]
      rw [tangentSpaceRHS_def, reVec_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hψ])
    exact h1.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm y.2 i).trans (le_max_right _ _))
      (abs_nonneg a))
  · have h2 : ‖(selfSimilarVF a s y).2 i‖ ≤ |a| * ‖y.1 i‖ := by
      dsimp only [selfSimilarVF]
      rw [normalSpaceRHS_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, norm_neg,
        norm_mul, hψ, Complex.norm_real, Real.norm_eq_abs]
    exact h2.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm y.1 i).trans (le_max_left _ _))
      (abs_nonneg a))

private lemma lipschitzWith_selfSimilarVF (a s : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (selfSimilarVF a s) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    have hsub : selfSimilarVF a s y₁ - selfSimilarVF a s y₂ = selfSimilarVF a s (y₁ - y₂) := by
      ext i
      · simp [selfSimilarVF, tangentSpaceRHS_def]; ring
      · simp [selfSimilarVF, normalSpaceRHS_def]; ring
    rw [dist_eq_norm, hsub, dist_eq_norm]
    exact norm_selfSimilarVF_le a s (y₁ - y₂)

private lemma continuous_selfSimilarVF (a : ℝ) (y : FrameState) :
    Continuous (fun s : ℝ ↦ selfSimilarVF a s y) := by
  have hψ : Continuous (fun s : ℝ ↦ selfSimilarNLS a 1 s) := by
    simp only [selfSimilarNLS_one_eq]; fun_prop
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · simp only [tangentSpaceRHS_def, reVec_apply, Pi.smul_apply, smul_eq_mul]
    exact Complex.continuous_re.comp ((Complex.continuous_conj.comp hψ).mul continuous_const)
  · simp only [normalSpaceRHS_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply]
    exact (hψ.mul continuous_const).neg

private lemma norm_frameState_le_one {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} (h : IsOrthonormalFrame T N) :
    ‖((T, N) : FrameState)‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_,
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
  · have hsq : T i ^ 2 ≤ 1 ^ 2 := by
      linarith [h.sq_add_normSq_eq_one i, Complex.normSq_nonneg (N i)]
    simpa [Real.norm_eq_abs] using sq_le_sq.mp hsq
  · have hnsq : ‖N i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; linarith [h.sq_add_normSq_eq_one i, sq_nonneg (T i)]
    simpa [abs_of_nonneg (norm_nonneg (N i))] using sq_le_sq.mp hnsq

private lemma hasDerivAt_fst_frameState {y : ℝ → FrameState} {v : FrameState} {s : ℝ}
    (h : HasDerivAt y v s) : HasDerivAt (fun r ↦ (y r).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℂ)).hasFDerivAt.comp_hasDerivAt s h

private lemma hasDerivAt_snd_frameState {y : ℝ → FrameState} {v : FrameState} {s : ℝ}
    (h : HasDerivAt y v s) : HasDerivAt (fun r ↦ (y r).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℂ)).hasFDerivAt.comp_hasDerivAt s h

private lemma satisfiesHasimotoSpaceSystem_iff_hasDerivAt_frameState
    {a s : ℝ} {y : ℝ → FrameState} :
    SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) (fun r ↦ (y r).1) (fun r ↦ (y r).2) s ↔
      HasDerivAt y (selfSimilarVF a s (y s)) s :=
  ⟨fun ⟨hT, hN⟩ ↦ hT.prodMk hN,
    fun h ↦ ⟨hasDerivAt_fst_frameState h, hasDerivAt_snd_frameState h⟩⟩

private noncomputable def selfSimilarStep (a : ℝ) : ℝ := 1 / (4 * (|a| + 1))

private lemma selfSimilarStep_pos (a : ℝ) : 0 < selfSimilarStep a := by
  unfold selfSimilarStep; positivity

private lemma exists_local_selfSimilarVF_sol (a t₀ : ℝ) {y₀ : FrameState} (hy₀ : ‖y₀‖ ≤ 1) :
    ∃ y : ℝ → FrameState, y t₀ = y₀ ∧
      ∀ s ∈ Ioo (t₀ - 2 * selfSimilarStep a) (t₀ + 2 * selfSimilarStep a),
        HasDerivAt y (selfSimilarVF a s (y s)) s := by
  let δ : ℝ := 2 * selfSimilarStep a
  let L : ℝ≥0 := ⟨3 * (|a| + 1), by positivity⟩
  let K : ℝ≥0 := ⟨|a|, abs_nonneg a⟩
  have hpl : IsPicardLindelof (selfSimilarVF a) (tmin := t₀ - δ) (tmax := t₀ + δ)
      ⟨t₀, by constructor <;> linarith [selfSimilarStep_pos a]⟩ y₀ 2 0 L K :=
    { lipschitzOnWith := fun s _ ↦ (lipschitzWith_selfSimilarVF a s).lipschitzOnWith
      continuousOn := fun y _ ↦ (continuous_selfSimilarVF a y).continuousOn
      norm_le := fun s _ y hy ↦ by
        have hy_le : ‖y‖ ≤ 3 := by
          linarith [norm_le_norm_sub_add y y₀,
            show ‖y - y₀‖ ≤ 2 by simpa [mem_closedBall, dist_eq_norm] using hy]
        calc ‖selfSimilarVF a s y‖ ≤ |a| * ‖y‖ := norm_selfSimilarVF_le a s y
          _ ≤ (|a| + 1) * 3 := by gcongr; linarith
          _ = (L : ℝ) := show (|a| + 1) * 3 = 3 * (|a| + 1) by ring
      mul_max_le := by
        change (L : ℝ) * max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) ≤ (2 : ℝ) - 0
        rw [show max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) = δ by simp [sub_eq_add_neg]]
        have hL_coe : (L : ℝ) = 3 * (|a| + 1) := rfl
        rw [hL_coe]; dsimp only [δ, selfSimilarStep]
        have hpos : |a| + 1 ≠ 0 := by positivity
        field_simp [hpos]; norm_num }
  obtain ⟨y, hy₀', hyderiv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y, hy₀', fun s hs ↦
    (hyderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

private lemma hasDerivAt_of_ev_eq {f g : ℝ → FrameState} {a s : ℝ}
    (heq : f =ᶠ[𝓝 s] g) (hg : HasDerivAt g (selfSimilarVF a s (g s)) s) :
    HasDerivAt f (selfSimilarVF a s (f s)) s :=
  (hg.congr_of_eventuallyEq heq).congr_deriv (by rw [heq.self_of_nhds])

private lemma exists_nat_selfSimilarVF_sol (a : ℝ) :
    ∀ n : ℕ, ∃ y : ℝ → FrameState, y 0 = (stdTangentVec, stdComplexOrthonormalPair) ∧
      ∀ s ∈ Ioo (-(((n : ℝ) + 1) * selfSimilarStep a)) (((n : ℝ) + 1) * selfSimilarStep a),
        HasDerivAt y (selfSimilarVF a s (y s)) s
  | 0 => by
    obtain ⟨y, hy0, hyd⟩ := exists_local_selfSimilarVF_sol a 0
      (norm_frameState_le_one isOrthonormalFrame_std)
    have hh := selfSimilarStep_pos a
    exact ⟨y, hy0, fun s hs ↦ by
      simp only [Nat.cast_zero, zero_add, one_mul] at hs
      exact hyd s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  | n + 1 => by
    obtain ⟨y, hy0, hyd⟩ := exists_nat_selfSimilarVF_sol a n
    let h := selfSimilarStep a
    have hh : 0 < h := selfSimilarStep_pos a
    let r : ℝ := ((n : ℝ) + 1) * h
    let tL : ℝ := -((n : ℝ) + 1 / 2) * h
    let tR : ℝ := ((n : ℝ) + 1 / 2) * h
    have htL_mem : tL ∈ Ioo (-r) r := by dsimp only [tL, r]; constructor <;> nlinarith
    have htR_mem : tR ∈ Ioo (-r) r := by dsimp only [tR, r]; constructor <;> nlinarith
    have htLR : tL < tR := by dsimp only [tL, tR]; nlinarith
    have horth : ∀ s ∈ Ioo (-r) r, IsOrthonormalFrame (y s).1 (y s).2 := fun s hs ↦
      isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex (convex_Ioo (-r) r)
        (show (0 : ℝ) ∈ Ioo (-r) r from by dsimp only [r]; constructor <;> nlinarith)
        (fun x hx ↦ satisfiesHasimotoSpaceSystem_iff_hasDerivAt_frameState.mpr (hyd x hx))
        (by rw [hy0]; exact isOrthonormalFrame_std) hs
    obtain ⟨gL, hgL0, hgLd⟩ := exists_local_selfSimilarVF_sol a tL
      (norm_frameState_le_one (horth tL htL_mem))
    obtain ⟨gR, hgR0, hgRd⟩ := exists_local_selfSimilarVF_sol a tR
      (norm_frameState_le_one (horth tR htR_mem))
    let y' : ℝ → FrameState := fun s ↦ if s < tL then gL s else if s ≤ tR then y s else gR s
    have hL_agree : EqOn gL y (Ioo (max (-r) (tL - 2 * h)) (min r (tL + 2 * h))) :=
      ODE_solution_unique_of_mem_Ioo (K := ⟨|a|, abs_nonneg a⟩) (s := fun _ ↦ univ) (t₀ := tL)
        (fun s _ ↦ (lipschitzWith_selfSimilarVF a s).lipschitzOnWith)
        ⟨max_lt_iff.mpr ⟨htL_mem.1, by linarith⟩, lt_min_iff.mpr ⟨htL_mem.2, by linarith⟩⟩
        (fun s hs ↦ ⟨hgLd s ⟨lt_of_le_of_lt (le_max_right _ _) hs.1,
          lt_of_lt_of_le hs.2 (min_le_right _ _)⟩, mem_univ _⟩)
        (fun s hs ↦ ⟨hyd s ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
          lt_of_lt_of_le hs.2 (min_le_left _ _)⟩, mem_univ _⟩) hgL0
    have hR_agree : EqOn gR y (Ioo (max (-r) (tR - 2 * h)) (min r (tR + 2 * h))) :=
      ODE_solution_unique_of_mem_Ioo (K := ⟨|a|, abs_nonneg a⟩) (s := fun _ ↦ univ) (t₀ := tR)
        (fun s _ ↦ (lipschitzWith_selfSimilarVF a s).lipschitzOnWith)
        ⟨max_lt_iff.mpr ⟨htR_mem.1, by linarith⟩, lt_min_iff.mpr ⟨htR_mem.2, by linarith⟩⟩
        (fun s hs ↦ ⟨hgRd s ⟨lt_of_le_of_lt (le_max_right _ _) hs.1,
          lt_of_lt_of_le hs.2 (min_le_right _ _)⟩, mem_univ _⟩)
        (fun s hs ↦ ⟨hyd s ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
          lt_of_lt_of_le hs.2 (min_le_left _ _)⟩, mem_univ _⟩) hgR0
    have htL0 : ¬(0 : ℝ) < tL := by dsimp [tL]; nlinarith
    have h0tR : (0 : ℝ) ≤ tR := by dsimp [tR]; nlinarith
    have hy'0 : y' 0 = (stdTangentVec, stdComplexOrthonormalPair) := by
      dsimp only [y']; split_ifs; exact hy0
    refine ⟨y', hy'0, fun s hs ↦ ?_⟩
    push_cast at hs
    have hs1 : -((↑n + 1 + 1) * h) < s := hs.1
    have hs2 : s < (↑n + 1 + 1) * h := hs.2
    rcases lt_trichotomy s tL with hsL | rfl | hsL
    · exact hasDerivAt_of_ev_eq ((eventually_lt_nhds hsL).mono fun _ hx ↦ by
        dsimp only [y']; simp [hx])
        (hgLd s ⟨by change tL - 2 * h < s; dsimp only [tL] at hsL hs1 ⊢; linarith,
          by change s < tL + 2 * h; dsimp only [tL] at hsL ⊢; linarith⟩)
    · have hnhL : Ioo (max (-r) (tL - 2 * h)) (min r (tL + 2 * h)) ∩ Iio tR ∈ 𝓝 tL :=
        (isOpen_Ioo.inter isOpen_Iio).mem_nhds
          ⟨⟨max_lt_iff.mpr ⟨htL_mem.1, by linarith⟩, lt_min_iff.mpr ⟨htL_mem.2, by linarith⟩⟩,
            htLR⟩
      refine hasDerivAt_of_ev_eq (Eventually.mono hnhL fun x hx ↦ ?_) (hyd tL htL_mem)
      have hlt : x < tR := Set.mem_Iio.mp hx.2
      dsimp only [y']; split_ifs <;> first | exact hL_agree hx.1 | rfl | linarith
    · rcases lt_trichotomy s tR with hsR | rfl | hsR
      · exact hasDerivAt_of_ev_eq
          (((eventually_gt_nhds hsL).and (eventually_lt_nhds hsR)).mono fun _ hx ↦ by
            dsimp only [y']; split_ifs <;> first | rfl | linarith [hx.1, hx.2])
          (hyd s ⟨htL_mem.1.trans hsL, hsR.trans htR_mem.2⟩)
      · have hnhR : Ioo (max (-r) (tR - 2 * h)) (min r (tR + 2 * h)) ∩ Ioi tL ∈ 𝓝 tR :=
          (isOpen_Ioo.inter isOpen_Ioi).mem_nhds
            ⟨⟨max_lt_iff.mpr ⟨htR_mem.1, by linarith⟩, lt_min_iff.mpr ⟨htR_mem.2, by linarith⟩⟩,
              htLR⟩
        refine hasDerivAt_of_ev_eq (Eventually.mono hnhR fun x hx ↦ ?_) (hyd tR htR_mem)
        have hgt : tL < x := Set.mem_Ioi.mp hx.2
        dsimp only [y']; split_ifs <;> first | linarith | rfl | exact hR_agree hx.1
      · exact hasDerivAt_of_ev_eq ((eventually_gt_nhds hsR).mono fun _ hx ↦ by
          dsimp only [y']; split_ifs <;> first | rfl | linarith)
          (hgRd s ⟨by change tR - 2 * h < s; dsimp only [tR] at hsR ⊢; linarith,
            by change s < tR + 2 * h; dsimp only [tR] at hs2 ⊢; linarith⟩)

private noncomputable def selfSimilarApprox (a : ℝ) (n : ℕ) : ℝ → FrameState :=
  Classical.choose (exists_nat_selfSimilarVF_sol a n)

private lemma selfSimilarApprox_spec (a : ℝ) (n : ℕ) :
    selfSimilarApprox a n 0 = (stdTangentVec, stdComplexOrthonormalPair) ∧
      ∀ s ∈ Ioo (-(((n : ℝ) + 1) * selfSimilarStep a)) (((n : ℝ) + 1) * selfSimilarStep a),
        HasDerivAt (selfSimilarApprox a n) (selfSimilarVF a s (selfSimilarApprox a n s)) s :=
  Classical.choose_spec (exists_nat_selfSimilarVF_sol a n)

private lemma selfSimilarApprox_eq {a : ℝ} {m n : ℕ} {s : ℝ} (hmn : m ≤ n)
    (hs : s ∈ Ioo (-(((m : ℝ) + 1) * selfSimilarStep a)) (((m : ℝ) + 1) * selfSimilarStep a)) :
    selfSimilarApprox a m s = selfSimilarApprox a n s := by
  have hh := selfSimilarStep_pos a
  have hrmn : ((m : ℝ) + 1) * selfSimilarStep a ≤ ((n : ℝ) + 1) * selfSimilarStep a := by gcongr
  have hsub := Ioo_subset_Ioo (neg_le_neg hrmn) hrmn
  refine ODE_solution_unique_of_mem_Ioo (K := ⟨|a|, abs_nonneg a⟩) (s := fun _ ↦ univ) (t₀ := 0)
    (fun r _ ↦ (lipschitzWith_selfSimilarVF a r).lipschitzOnWith) ⟨by nlinarith, by nlinarith⟩
    (fun r hr ↦ ⟨(selfSimilarApprox_spec a m).2 r hr, mem_univ _⟩)
    (fun r hr ↦ ⟨(selfSimilarApprox_spec a n).2 r (hsub hr), mem_univ _⟩)
    ((selfSimilarApprox_spec a m).1.trans (selfSimilarApprox_spec a n).1.symm) hs

private noncomputable def selfSimilarIdx (a s : ℝ) : ℕ := Nat.ceil (|s| / selfSimilarStep a) + 1

private lemma mem_Ioo_selfSimilarIdx (a s : ℝ) :
    s ∈ Ioo (-(((selfSimilarIdx a s : ℝ) + 1) * selfSimilarStep a))
      (((selfSimilarIdx a s : ℝ) + 1) * selfSimilarStep a) := by
  have hh := selfSimilarStep_pos a
  have h1 : |s| ≤ (Nat.ceil (|s| / selfSimilarStep a) : ℝ) * selfSimilarStep a :=
    (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hidx : (selfSimilarIdx a s : ℝ) = (Nat.ceil (|s| / selfSimilarStep a) : ℝ) + 1 := by
    push_cast [selfSimilarIdx]; rfl
  have hlt : |s| < ((selfSimilarIdx a s : ℝ) + 1) * selfSimilarStep a := by nlinarith
  exact ⟨neg_lt.mpr (lt_of_le_of_lt (neg_le_abs s) hlt), lt_of_le_of_lt (le_abs_self s) hlt⟩

/-- Global Picard–Lindelöf existence of a solution `(P, Q)` to the self-similar spatial Hasimoto
system starting at `(e₁, e₂ + i e₃)`. -/
lemma exists_global_selfSimilarPQ_sol (a : ℝ) :
    ∃ (P : ℝ → Fin 3 → ℝ) (Q : ℝ → Fin 3 → ℂ),
      P 0 = stdTangentVec ∧ Q 0 = stdComplexOrthonormalPair ∧
        ∀ s, SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) P Q s := by
  let PQ : ℝ → FrameState := fun s ↦ selfSimilarApprox a (selfSimilarIdx a s) s
  refine ⟨fun s ↦ (PQ s).1, fun s ↦ (PQ s).2,
    congrArg Prod.fst (selfSimilarApprox_spec a (selfSimilarIdx a 0)).1,
    congrArg Prod.snd (selfSimilarApprox_spec a (selfSimilarIdx a 0)).1, fun s ↦ ?_⟩
  let K : ℕ := Nat.ceil ((|s| + 1) / selfSimilarStep a) + 1
  have hh := selfSimilarStep_pos a
  have h1 : |s| + 1 ≤ (Nat.ceil ((|s| + 1) / selfSimilarStep a) : ℝ) * selfSimilarStep a :=
    (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hK : (K : ℝ) = (Nat.ceil ((|s| + 1) / selfSimilarStep a) : ℝ) + 1 := by
    push_cast [K]; rfl
  have hlt : |s| + 1 < ((K : ℝ) + 1) * selfSimilarStep a := by nlinarith
  have hsK : s ∈ Ioo (-(((K : ℝ) + 1) * selfSimilarStep a)) (((K : ℝ) + 1) * selfSimilarStep a) :=
    ⟨neg_lt.mpr (lt_of_le_of_lt (neg_le_abs s) (by linarith)),
      lt_of_le_of_lt (le_abs_self s) (by linarith)⟩
  have heq_val : PQ s = selfSimilarApprox a K s :=
    selfSimilarApprox_eq (Nat.add_le_add_right (Nat.ceil_mono
      (div_le_div_of_nonneg_right (by linarith) hh.le)) 1) (mem_Ioo_selfSimilarIdx a s)
  have heq_nhds : PQ =ᶠ[𝓝 s] selfSimilarApprox a K := by
    filter_upwards [ball_mem_nhds s zero_lt_one] with y hy
    have h1y := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hy)
    have hy_abs : |y| < |s| + 1 :=
      abs_lt.mpr ⟨by linarith [neg_le_abs s], by linarith [le_abs_self s]⟩
    exact selfSimilarApprox_eq (Nat.add_le_add_right (Nat.ceil_mono
      (div_le_div_of_nonneg_right hy_abs.le hh.le)) 1) (mem_Ioo_selfSimilarIdx a y)
  have hder := ((selfSimilarApprox_spec a K).2 s hsK).congr_of_eventuallyEq heq_nhds
  rw [← heq_val] at hder
  exact satisfiesHasimotoSpaceSystem_iff_hasDerivAt_frameState.mpr hder

/-- Global self-similar tangent frame $P_a : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def selfSimilarP (a : ℝ) : ℝ → Fin 3 → ℝ :=
  Classical.choose (exists_global_selfSimilarPQ_sol a)

/-- Global self-similar complex normal frame $Q_a : \mathbb{R} \to \mathbb{C}^3$. -/
noncomputable def selfSimilarQ (a : ℝ) : ℝ → Fin 3 → ℂ :=
  Classical.choose (Classical.choose_spec (exists_global_selfSimilarPQ_sol a))

private lemma selfSimilarP_Q_spec (a : ℝ) :
    selfSimilarP a 0 = stdTangentVec ∧ selfSimilarQ a 0 = stdComplexOrthonormalPair ∧
      ∀ s, SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) (selfSimilarP a) (selfSimilarQ a) s :=
  Classical.choose_spec (Classical.choose_spec (exists_global_selfSimilarPQ_sol a))

@[simp] theorem selfSimilarP_zero (a : ℝ) : selfSimilarP a 0 = stdTangentVec :=
  (selfSimilarP_Q_spec a).1

@[simp] theorem selfSimilarQ_zero (a : ℝ) : selfSimilarQ a 0 = stdComplexOrthonormalPair :=
  (selfSimilarP_Q_spec a).2.1

/-- `(selfSimilarP a, selfSimilarQ a)` solves the spatial Hasimoto ODE system globally for
`selfSimilarNLS a 1`. -/
theorem satisfiesHasimotoSpaceSystem_selfSimilarP_Q (a s : ℝ) :
    SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) (selfSimilarP a) (selfSimilarQ a) s :=
  (selfSimilarP_Q_spec a).2.2 s

/-- Pointwise derivative of `selfSimilarP a` given by the spatial Hasimoto tangent equation. -/
theorem hasDerivAt_selfSimilarP (a s : ℝ) :
    HasDerivAt (selfSimilarP a) (tangentSpaceRHS (selfSimilarNLS a 1 s) (selfSimilarQ a s)) s :=
  (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a s).1

/-- Pointwise derivative of `selfSimilarQ a` given by the spatial Hasimoto normal equation. -/
theorem hasDerivAt_selfSimilarQ (a s : ℝ) :
    HasDerivAt (selfSimilarQ a) (normalSpaceRHS (selfSimilarNLS a 1 s) (selfSimilarP a s)) s :=
  (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a s).2

/-- Global differentiability of `selfSimilarP a` on `ℝ`. -/
theorem differentiable_selfSimilarP (a : ℝ) : Differentiable ℝ (selfSimilarP a) :=
  fun s ↦ (hasDerivAt_selfSimilarP a s).differentiableAt

/-- Global differentiability of `selfSimilarQ a` on `ℝ`. -/
theorem differentiable_selfSimilarQ (a : ℝ) : Differentiable ℝ (selfSimilarQ a) :=
  fun s ↦ (hasDerivAt_selfSimilarQ a s).differentiableAt

/-- Global uniqueness of `(selfSimilarP a, selfSimilarQ a)` among all solutions of the spatial
Hasimoto system for `selfSimilarNLS a 1` starting at `(e₁, e₂ + i e₃)`. -/
theorem selfSimilarPQ_unique (a : ℝ) {P : ℝ → Fin 3 → ℝ} {Q : ℝ → Fin 3 → ℂ}
    (hsys : ∀ s, SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) P Q s)
    (hP0 : P 0 = stdTangentVec) (hQ0 : Q 0 = stdComplexOrthonormalPair) :
    P = selfSimilarP a ∧ Q = selfSimilarQ a := by
  have heq : (fun s : ℝ ↦ ((P s, Q s) : FrameState)) =
      fun s ↦ ((selfSimilarP a s, selfSimilarQ a s) : FrameState) :=
    ODE_solution_unique_univ (K := ⟨|a|, abs_nonneg a⟩) (s := fun _ ↦ univ) (t₀ := 0)
      (fun s ↦ (lipschitzWith_selfSimilarVF a s).lipschitzOnWith)
      (fun s ↦ ⟨satisfiesHasimotoSpaceSystem_iff_hasDerivAt_frameState.mp (hsys s), mem_univ _⟩)
      (fun s ↦ ⟨satisfiesHasimotoSpaceSystem_iff_hasDerivAt_frameState.mp
        (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a s), mem_univ _⟩)
      (Prod.ext (hP0.trans (selfSimilarP_zero a).symm) (hQ0.trans (selfSimilarQ_zero a).symm))
  exact ⟨funext fun s ↦ congrArg Prod.fst (congrFun heq s),
    funext fun s ↦ congrArg Prod.snd (congrFun heq s)⟩

/-- `(selfSimilarP a s, selfSimilarQ a s)` is an orthonormal frame for all `s : ℝ`. -/
theorem isOrthonormalFrame_selfSimilarP_Q (a s : ℝ) :
    IsOrthonormalFrame (selfSimilarP a s) (selfSimilarQ a s) :=
  isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem
    (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a)
    (by rw [selfSimilarP_zero, selfSimilarQ_zero]; exact isOrthonormalFrame_std) s

/-- `(selfSimilarP a s, selfSimilarQ a s)` is a right-handed oriented orthonormal frame for all
`s : ℝ`. -/
theorem isOrientedOrthonormalFrame_selfSimilarP_Q (a s : ℝ) :
    IsOrientedOrthonormalFrame (selfSimilarP a s) (selfSimilarQ a s) :=
  isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem
    (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a)
    (by rw [selfSimilarP_zero, selfSimilarQ_zero]; exact isOrientedOrthonormalFrame_std) s

/-- Spatial reflection parity of `(selfSimilarP a, selfSimilarQ a)`. -/
theorem selfSimilarPQ_parity (a s : ℝ) :
    selfSimilarP a (-s) 0 = selfSimilarP a s 0 ∧
      selfSimilarP a (-s) 1 = -selfSimilarP a s 1 ∧
      selfSimilarP a (-s) 2 = -selfSimilarP a s 2 ∧
      selfSimilarQ a (-s) 0 = -selfSimilarQ a s 0 ∧
      selfSimilarQ a (-s) 1 = selfSimilarQ a s 1 ∧
      selfSimilarQ a (-s) 2 = selfSimilarQ a s 2 := by
  let P_tilde : ℝ → Fin 3 → ℝ := fun r i ↦
    if i = 0 then selfSimilarP a (-r) 0 else -selfSimilarP a (-r) i
  let Q_tilde : ℝ → Fin 3 → ℂ := fun r i ↦
    if i = 0 then -selfSimilarQ a (-r) 0 else selfSimilarQ a (-r) i
  have hsys_tilde : ∀ r, SatisfiesHasimotoSpaceSystem (selfSimilarNLS a 1) P_tilde Q_tilde r := by
    intro r
    have hψ : selfSimilarNLS a 1 (-r) = selfSimilarNLS a 1 r := by
      rw [selfSimilarNLS_def, selfSimilarNLS_def]; simp
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1 : ℝ) r := (hasDerivAt_id r).neg
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · have hPi := ((hasDerivAt_pi.mp (hasDerivAt_selfSimilarP a (-r))) i).scomp r hneg
      fin_cases i
      · exact hPi.congr_deriv (by simp [Q_tilde, tangentSpaceRHS_def, hψ])
      · exact hPi.neg.congr_deriv (by simp [Q_tilde, tangentSpaceRHS_def, hψ])
      · exact hPi.neg.congr_deriv (by simp [Q_tilde, tangentSpaceRHS_def, hψ])
    · have hQi := ((hasDerivAt_pi.mp (hasDerivAt_selfSimilarQ a (-r))) i).scomp r hneg
      fin_cases i
      · exact hQi.neg.congr_deriv (by simp [P_tilde, normalSpaceRHS_def, hψ])
      · exact hQi.congr_deriv (by simp [P_tilde, normalSpaceRHS_def, hψ])
      · exact hQi.congr_deriv (by simp [P_tilde, normalSpaceRHS_def, hψ])
  have hstdP : stdTangentVec 1 = 0 ∧ stdTangentVec 2 = 0 := ⟨rfl, rfl⟩
  have hstdQ : stdComplexOrthonormalPair 0 = 0 := rfl
  have hP0 : P_tilde 0 = stdTangentVec := by ext i; fin_cases i <;> simp [P_tilde, hstdP]
  have hQ0 : Q_tilde 0 = stdComplexOrthonormalPair := by
    ext i; fin_cases i <;> simp [Q_tilde, hstdQ]
  obtain ⟨hPeq, hQeq⟩ := selfSimilarPQ_unique a hsys_tilde hP0 hQ0
  refine ⟨congr_fun (congrFun hPeq s) 0, ?_, ?_, ?_,
      congr_fun (congrFun hQeq s) 1, congr_fun (congrFun hQeq s) 2⟩
  · exact neg_eq_iff_eq_neg.mp (by simpa [P_tilde] using congr_fun (congrFun hPeq s) 1)
  · exact neg_eq_iff_eq_neg.mp (by simpa [P_tilde] using congr_fun (congrFun hPeq s) 2)
  · exact neg_eq_iff_eq_neg.mp (by simpa [Q_tilde] using congr_fun (congrFun hQeq s) 0)

/-- At $a = 0$, $P_0(s) = e_1$ identically. -/
@[simp] theorem selfSimilarP_zero_param (s : ℝ) : selfSimilarP 0 s = stdTangentVec :=
  (congrFun (selfSimilarPQ_unique (P := fun _ ↦ stdTangentVec)
      (Q := fun _ ↦ stdComplexOrthonormalPair) 0
      (fun _ ↦ ⟨by simpa using hasDerivAt_const _ stdTangentVec,
        by simpa using hasDerivAt_const _ stdComplexOrthonormalPair⟩) rfl rfl).1 s).symm

/-- At $a = 0$, $Q_0(s) = e_2 + i e_3$ identically. -/
@[simp] theorem selfSimilarQ_zero_param (s : ℝ) : selfSimilarQ 0 s = stdComplexOrthonormalPair :=
  (congrFun (selfSimilarPQ_unique (P := fun _ ↦ stdTangentVec)
      (Q := fun _ ↦ stdComplexOrthonormalPair) 0
      (fun _ ↦ ⟨by simpa using hasDerivAt_const _ stdTangentVec,
        by simpa using hasDerivAt_const _ stdComplexOrthonormalPair⟩) rfl rfl).2 s).symm

/-- Exact second spatial derivative $P_a''(s) =
\frac{s}{2}\Im(a e^{-i s^2 / 4} Q_a(s)) - a^2 P_a(s)$. -/
theorem hasDerivAt_deriv_selfSimilarP (a s : ℝ) :
    HasDerivAt (deriv (selfSimilarP a))
      ((s / 2) • imVec (starRingEnd ℂ (selfSimilarNLS a 1 s) • selfSimilarQ a s) -
        a ^ 2 • selfSimilarP a s) s := by
  have h2 := hasDerivAt_deriv_tangent_of_hasimoto
    (Eventually.of_forall (satisfiesHasimotoSpaceSystem_selfSimilarP_Q a))
    (hasDerivAt_selfSimilarNLS_x a 1 s)
  rw [normSq_selfSimilarNLS zero_lt_one s, div_one] at h2
  refine h2.congr_deriv ?_; ext i
  simp only [tangentSpaceRHS_def, reVec_apply, imVec_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  push_cast; simp [Complex.mul_re, Complex.mul_im]; ring

end SelfSimilarFrameODE

/-! ### 3. Asymptotic Corners, Self-Similar Frame, and Binormal Flow Curve -/

section SelfSimilarAsymptoticsAndGeometry

open Complex Filter Matrix MeasureTheory Set Topology

/-- Existence of two-sided asymptotic corner limits `(A_a^±, B_a^±)` of the self-similar frame
`(selfSimilarP a, selfSimilarQ a)`. -/
lemma exists_asymptotic_limits_selfSimilar (a : ℝ) :
    ∃ (A_plus A_minus : Fin 3 → ℝ) (B_plus B_minus : Fin 3 → ℂ),
      IsOrientedOrthonormalFrame A_plus B_plus ∧
      IsOrientedOrthonormalFrame A_minus B_minus ∧
      Tendsto (selfSimilarP a) atTop (𝓝 A_plus) ∧
      Tendsto (selfSimilarP a) atBot (𝓝 A_minus) ∧
      Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atTop (𝓝 B_plus) ∧
      Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atBot (𝓝 B_minus) := by
  have hsys : ∀ s, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a (fun _ _ ↦ 0) 1)
      (selfSimilarP a) (selfSimilarQ a) s := fun s ↦ by
    rw [show pseudoConformalNLS a (fun _ _ ↦ 0) 1 = selfSimilarNLS a 1 from
      funext (pseudoConformalNLS_zero a 1)]
    exact satisfiesHasimotoSpaceSystem_selfSimilarP_Q a s
  exact exists_tendsto_oriented_hasimoto_frame_atTop_atBot zero_lt_one
    (u := fun _ _ ↦ 0) isSobolevH4_zero.isSobolevH3.isSobolevH2.isSobolevH1 hsys
    (isOrientedOrthonormalFrame_selfSimilarP_Q a 0)

/-- Positive-axis corner tangent $A_a^+ = \lim_{s \to +\infty} P_a(s)$. -/
noncomputable def selfSimilarAsymptoticTangentPlus (a : ℝ) : Fin 3 → ℝ :=
  Classical.choose (exists_asymptotic_limits_selfSimilar a)

/-- Negative-axis corner tangent $A_a^- = \lim_{s \to -\infty} P_a(s)$. -/
noncomputable def selfSimilarAsymptoticTangentMinus (a : ℝ) : Fin 3 → ℝ :=
  Classical.choose (Classical.choose_spec (exists_asymptotic_limits_selfSimilar a))

/-- Positive-axis asymptotic modulated normal $B_a^+ = \lim_{s \to +\infty} e^{i a^2 \log|s|}
Q_a(s)$. -/
noncomputable def selfSimilarAsymptoticNormalPlus (a : ℝ) : Fin 3 → ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_asymptotic_limits_selfSimilar a)))

/-- Negative-axis asymptotic modulated normal $B_a^- = \lim_{s \to -\infty} e^{i a^2 \log|s|}
Q_a(s)$. -/
noncomputable def selfSimilarAsymptoticNormalMinus (a : ℝ) : Fin 3 → ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_asymptotic_limits_selfSimilar a))))

private lemma asymptotic_limits_selfSimilar_spec (a : ℝ) :
    IsOrientedOrthonormalFrame (selfSimilarAsymptoticTangentPlus a)
        (selfSimilarAsymptoticNormalPlus a) ∧
      IsOrientedOrthonormalFrame (selfSimilarAsymptoticTangentMinus a)
        (selfSimilarAsymptoticNormalMinus a) ∧
      Tendsto (selfSimilarP a) atTop (𝓝 (selfSimilarAsymptoticTangentPlus a)) ∧
      Tendsto (selfSimilarP a) atBot (𝓝 (selfSimilarAsymptoticTangentMinus a)) ∧
      Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atTop
        (𝓝 (selfSimilarAsymptoticNormalPlus a)) ∧
      Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atBot
        (𝓝 (selfSimilarAsymptoticNormalMinus a)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_asymptotic_limits_selfSimilar a))))

/-- `(A_a^+, B_a^+)` is a right-handed oriented orthonormal frame. -/
theorem isOrientedOrthonormalFrame_selfSimilarAsymptoticPlus (a : ℝ) :
    IsOrientedOrthonormalFrame (selfSimilarAsymptoticTangentPlus a)
      (selfSimilarAsymptoticNormalPlus a) := (asymptotic_limits_selfSimilar_spec a).1

/-- `(A_a^-, B_a^-)` is a right-handed oriented orthonormal frame. -/
theorem isOrientedOrthonormalFrame_selfSimilarAsymptoticMinus (a : ℝ) :
    IsOrientedOrthonormalFrame (selfSimilarAsymptoticTangentMinus a)
      (selfSimilarAsymptoticNormalMinus a) := (asymptotic_limits_selfSimilar_spec a).2.1

/-- Spatial limit $\lim_{s \to +\infty} P_a(s) = A_a^+$. -/
theorem tendsto_selfSimilarP_atTop (a : ℝ) :
    Tendsto (selfSimilarP a) atTop (𝓝 (selfSimilarAsymptoticTangentPlus a)) :=
  (asymptotic_limits_selfSimilar_spec a).2.2.1

/-- Spatial limit $\lim_{s \to -\infty} P_a(s) = A_a^-$. -/
theorem tendsto_selfSimilarP_atBot (a : ℝ) :
    Tendsto (selfSimilarP a) atBot (𝓝 (selfSimilarAsymptoticTangentMinus a)) :=
  (asymptotic_limits_selfSimilar_spec a).2.2.2.1

/-- Modulated normal limit $\lim_{s \to +\infty} e^{i\Phi(a, 1, s)} Q_a(s) = B_a^+$. -/
theorem tendsto_modulatedNormal_selfSimilarQ_atTop (a : ℝ) :
    Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atTop
      (𝓝 (selfSimilarAsymptoticNormalPlus a)) := (asymptotic_limits_selfSimilar_spec a).2.2.2.2.1

/-- Modulated normal limit $\lim_{s \to -\infty} e^{i\Phi(a, 1, s)} Q_a(s) = B_a^-$. -/
theorem tendsto_modulatedNormal_selfSimilarQ_atBot (a : ℝ) :
    Tendsto (fun s ↦ modulatedNormal a 1 s (selfSimilarQ a s)) atBot
      (𝓝 (selfSimilarAsymptoticNormalMinus a)) := (asymptotic_limits_selfSimilar_spec a).2.2.2.2.2

/-- Parity symmetries of $(A_a^-, B_a^-)$ relative to $(A_a^+, B_a^+)$. -/
theorem selfSimilarAsymptotic_parity (a : ℝ) :
    selfSimilarAsymptoticTangentMinus a 0 = selfSimilarAsymptoticTangentPlus a 0 ∧
      selfSimilarAsymptoticTangentMinus a 1 = -selfSimilarAsymptoticTangentPlus a 1 ∧
      selfSimilarAsymptoticTangentMinus a 2 = -selfSimilarAsymptoticTangentPlus a 2 ∧
      selfSimilarAsymptoticNormalMinus a 0 = -selfSimilarAsymptoticNormalPlus a 0 ∧
      selfSimilarAsymptoticNormalMinus a 1 = selfSimilarAsymptoticNormalPlus a 1 ∧
      selfSimilarAsymptoticNormalMinus a 2 = selfSimilarAsymptoticNormalPlus a 2 := by
  have hP := tendsto_pi_nhds.mp (tendsto_selfSimilarP_atTop a)
  have hPbot := tendsto_pi_nhds.mp (tendsto_selfSimilarP_atBot a)
  have hQ := tendsto_pi_nhds.mp (tendsto_modulatedNormal_selfSimilarQ_atTop a)
  have hQbot := tendsto_pi_nhds.mp (tendsto_modulatedNormal_selfSimilarQ_atBot a)
  have hmod_neg : ∀ s : ℝ, modulationPhase a 1 (-s) = modulationPhase a 1 s := fun _ ↦ by
    simp [modulationPhase_def]
  refine ⟨tendsto_nhds_unique (hPbot 0) (((hP 0).comp tendsto_neg_atBot_atTop).congr fun s ↦ by
      dsimp only [Function.comp_def]; exact (selfSimilarPQ_parity a s).1),
    tendsto_nhds_unique (hPbot 1) ((((hP 1).neg).comp tendsto_neg_atBot_atTop).congr fun s ↦ by
      dsimp only [Function.comp_def]; linarith [(selfSimilarPQ_parity a s).2.1]),
    tendsto_nhds_unique (hPbot 2) ((((hP 2).neg).comp tendsto_neg_atBot_atTop).congr fun s ↦ by
      dsimp only [Function.comp_def]; linarith [(selfSimilarPQ_parity a s).2.2.1]), ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hQbot 0)
      ((((hQ 0).neg).comp tendsto_neg_atBot_atTop).congr fun s ↦ ?_)
    dsimp only [Function.comp_def, modulatedNormal_apply]
    rw [hmod_neg, (selfSimilarPQ_parity a s).2.2.2.1]; ring
  · refine tendsto_nhds_unique (hQbot 1) (((hQ 1).comp tendsto_neg_atBot_atTop).congr fun s ↦ ?_)
    dsimp only [Function.comp_def, modulatedNormal_apply]
    rw [hmod_neg, (selfSimilarPQ_parity a s).2.2.2.2.1]
  · refine tendsto_nhds_unique (hQbot 2) (((hQ 2).comp tendsto_neg_atBot_atTop).congr fun s ↦ ?_)
    dsimp only [Function.comp_def, modulatedNormal_apply]
    rw [hmod_neg, (selfSimilarPQ_parity a s).2.2.2.2.2]

@[simp] theorem selfSimilarAsymptoticTangentPlus_zero :
    selfSimilarAsymptoticTangentPlus 0 = stdTangentVec :=
  tendsto_nhds_unique (tendsto_selfSimilarP_atTop 0)
    (tendsto_const_nhds.congr fun s ↦ (selfSimilarP_zero_param s).symm)

@[simp] theorem selfSimilarAsymptoticTangentMinus_zero :
    selfSimilarAsymptoticTangentMinus 0 = stdTangentVec :=
  tendsto_nhds_unique (tendsto_selfSimilarP_atBot 0)
    (tendsto_const_nhds.congr fun s ↦ (selfSimilarP_zero_param s).symm)

@[simp] theorem selfSimilarAsymptoticNormalPlus_zero :
    selfSimilarAsymptoticNormalPlus 0 = stdComplexOrthonormalPair :=
  tendsto_nhds_unique (tendsto_modulatedNormal_selfSimilarQ_atTop 0)
    (tendsto_const_nhds.congr fun s ↦ by ext i; simp [modulatedNormal_apply, modulationPhase_def])

@[simp] theorem selfSimilarAsymptoticNormalMinus_zero :
    selfSimilarAsymptoticNormalMinus 0 = stdComplexOrthonormalPair :=
  tendsto_nhds_unique (tendsto_modulatedNormal_selfSimilarQ_atBot 0)
    (tendsto_const_nhds.congr fun s ↦ by ext i; simp [modulatedNormal_apply, modulationPhase_def])

/-- Self-similar spacetime tangent vector $T_a(t, x) = P_a(x / \sqrt{t})$ for $t > 0$, extended
to the corner trace $A_a^{\mathrm{sgn}(x)}$ at $t = 0$. -/
noncomputable def selfSimilarFrameT (a t x : ℝ) : Fin 3 → ℝ :=
  if 0 < t then selfSimilarP a (x / Real.sqrt t)
  else if t = 0 then
    if 0 ≤ x then selfSimilarAsymptoticTangentPlus a else selfSimilarAsymptoticTangentMinus a
  else 0

/-- Self-similar spacetime complex normal vector $N_a(t, x) = Q_a(x / \sqrt{t})$ for $t > 0$. -/
noncomputable def selfSimilarFrameN (a t x : ℝ) : Fin 3 → ℂ :=
  if 0 < t then selfSimilarQ a (x / Real.sqrt t) else 0

/-- $t = 0$ modulated normal trace $\tilde{N}_{a, 0}(x) = B_a^{\mathrm{sgn}(x)}$. -/
noncomputable def selfSimilarModulatedTrace (a x : ℝ) : Fin 3 → ℂ :=
  if 0 ≤ x then selfSimilarAsymptoticNormalPlus a else selfSimilarAsymptoticNormalMinus a

/-- Definitional unfolding of `selfSimilarFrameT`. -/
theorem selfSimilarFrameT_def (a t x : ℝ) :
    selfSimilarFrameT a t x =
      if 0 < t then selfSimilarP a (x / Real.sqrt t)
      else if t = 0 then if 0 ≤ x then
        selfSimilarAsymptoticTangentPlus a else selfSimilarAsymptoticTangentMinus a
      else 0 := rfl

/-- Evaluation of `selfSimilarFrameT a t x` for positive time `t > 0`. -/
theorem selfSimilarFrameT_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    selfSimilarFrameT a t x = selfSimilarP a (x / Real.sqrt t) := by simp [selfSimilarFrameT, ht]

/-- Evaluation of `selfSimilarFrameT a 0 x` at the singularity time `t = 0`. -/
theorem selfSimilarFrameT_zero (a x : ℝ) :
    selfSimilarFrameT a 0 x = if 0 ≤ x then
      selfSimilarAsymptoticTangentPlus a else selfSimilarAsymptoticTangentMinus a := by
  simp [selfSimilarFrameT]

/-- Evaluation of `selfSimilarFrameT a 0 x` on the nonnegative half-line `x ≥ 0`. -/
theorem selfSimilarFrameT_zero_of_pos (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    selfSimilarFrameT a 0 x = selfSimilarAsymptoticTangentPlus a := by
  simp [selfSimilarFrameT_zero, hx]

/-- Evaluation of `selfSimilarFrameT a 0 x` on the negative half-line `x < 0`. -/
theorem selfSimilarFrameT_zero_of_neg (a : ℝ) {x : ℝ} (hx : x < 0) :
    selfSimilarFrameT a 0 x = selfSimilarAsymptoticTangentMinus a := by
  simp [selfSimilarFrameT_zero, not_le.mpr hx]

/-- Definitional unfolding of `selfSimilarFrameN`. -/
theorem selfSimilarFrameN_def (a t x : ℝ) :
    selfSimilarFrameN a t x = if 0 < t then selfSimilarQ a (x / Real.sqrt t) else 0 := rfl

/-- Evaluation of `selfSimilarFrameN a t x` for positive time `t > 0`. -/
theorem selfSimilarFrameN_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    selfSimilarFrameN a t x = selfSimilarQ a (x / Real.sqrt t) := by simp [selfSimilarFrameN, ht]

@[simp] theorem selfSimilarFrameN_zero (a x : ℝ) : selfSimilarFrameN a 0 x = 0 := by
  simp [selfSimilarFrameN]

/-- Definitional unfolding of `selfSimilarModulatedTrace`. -/
theorem selfSimilarModulatedTrace_def (a x : ℝ) :
    selfSimilarModulatedTrace a x =
      if 0 ≤ x then selfSimilarAsymptoticNormalPlus a
      else selfSimilarAsymptoticNormalMinus a := rfl

/-- Evaluation of `selfSimilarModulatedTrace a x` on `x ≥ 0`. -/
theorem selfSimilarModulatedTrace_of_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    selfSimilarModulatedTrace a x = selfSimilarAsymptoticNormalPlus a := by
  simp [selfSimilarModulatedTrace, hx]

/-- Evaluation of `selfSimilarModulatedTrace a x` on `x < 0`. -/
theorem selfSimilarModulatedTrace_of_neg (a : ℝ) {x : ℝ} (hx : x < 0) :
    selfSimilarModulatedTrace a x = selfSimilarAsymptoticNormalMinus a := by
  simp [selfSimilarModulatedTrace, not_le.mpr hx]

/-- `(selfSimilarFrameT a t x, selfSimilarFrameN a t x)` is a right-handed oriented orthonormal
frame for every `t > 0` and `x : ℝ`. -/
theorem isOrientedOrthonormalFrame_selfSimilarFrame (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IsOrientedOrthonormalFrame (selfSimilarFrameT a t x) (selfSimilarFrameN a t x) := by
  rw [selfSimilarFrameT_of_pos a ht x, selfSimilarFrameN_of_pos a ht x]
  exact isOrientedOrthonormalFrame_selfSimilarP_Q a (x / Real.sqrt t)

private lemma selfSimilarNLS_eq_inv_sqrt_mul (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    selfSimilarNLS a t x = (Real.sqrt t : ℂ)⁻¹ * selfSimilarNLS a 1 (x / Real.sqrt t) := by
  rw [selfSimilarNLS_def, selfSimilarNLS_def]
  have hsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by norm_cast; exact Real.sq_sqrt ht.le
  have hne : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [Real.sqrt_one, ofReal_one, div_one]; push_cast; rw [div_pow, hsq]; field_simp [hne]

private lemma hasDerivAt_selfSimilarFrameT_x {a t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (selfSimilarFrameT a t)
      (tangentSpaceRHS (selfSimilarNLS a t x) (selfSimilarFrameN a t x)) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
    simpa [div_eq_mul_inv, one_mul] using (hasDerivAt_id x).div_const (Real.sqrt t)
  have hcomp := (hasDerivAt_selfSimilarP a (x / Real.sqrt t)).scomp x hdiv
  rw [show selfSimilarFrameT a t = fun y ↦ selfSimilarP a (y / Real.sqrt t) from
    funext fun y ↦ selfSimilarFrameT_of_pos a ht y, selfSimilarFrameN_of_pos a ht x]
  refine hcomp.congr_deriv ?_
  ext i; simp [selfSimilarNLS_eq_inv_sqrt_mul a ht x, tangentSpaceRHS_def, mul_assoc]

private lemma hasDerivAt_selfSimilarFrameN_x {a t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (selfSimilarFrameN a t)
      (normalSpaceRHS (selfSimilarNLS a t x) (selfSimilarFrameT a t x)) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
    simpa [div_eq_mul_inv, one_mul] using (hasDerivAt_id x).div_const (Real.sqrt t)
  have hcomp := (hasDerivAt_selfSimilarQ a (x / Real.sqrt t)).scomp x hdiv
  rw [show selfSimilarFrameN a t = fun y ↦ selfSimilarQ a (y / Real.sqrt t) from
    funext fun y ↦ selfSimilarFrameN_of_pos a ht y, selfSimilarFrameT_of_pos a ht x]
  refine hcomp.congr_deriv ?_
  ext i; simp [selfSimilarNLS_eq_inv_sqrt_mul a ht x, normalSpaceRHS_def, mul_assoc]

private lemma hasDerivAt_div_sqrt_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x / Real.sqrt τ) (-(x / (2 * t * Real.sqrt t))) t := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hd : HasDerivAt (fun τ : ℝ ↦ x / Real.sqrt τ)
      (x * -(1 / (2 * Real.sqrt t) / Real.sqrt t ^ 2)) t := by
    simpa [div_eq_mul_inv] using ((Real.hasDerivAt_sqrt ht.ne').inv hsqrt_ne).const_mul x
  exact hd.congr_deriv (by rw [Real.sq_sqrt ht.le]; field_simp)

private lemma hasDerivAt_selfSimilarFrameT_t {a t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ ↦ selfSimilarFrameT a τ x)
      (tangentTimeRHS (deriv (selfSimilarNLS a t) x) (selfSimilarFrameN a t x)) t := by
  have hcomp := (hasDerivAt_selfSimilarP a (x / Real.sqrt t)).scomp t (hasDerivAt_div_sqrt_t ht x)
  have heq : (fun τ ↦ selfSimilarFrameT a τ x) =ᶠ[𝓝 t] fun τ ↦ selfSimilarP a (x / Real.sqrt τ) :=
    (lt_mem_nhds ht).mono fun _ hτ ↦ selfSimilarFrameT_of_pos a hτ x
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [(hasDerivAt_selfSimilarNLS_x a t x).deriv, selfSimilarFrameN_of_pos a ht x]
  ext i
  simp only [tangentTimeRHS_def, tangentSpaceRHS_def, imVec_apply, reVec_apply, Pi.smul_apply,
    smul_eq_mul, selfSimilarNLS_eq_inv_sqrt_mul a ht x, map_mul, map_div₀, map_inv₀,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  set w := starRingEnd ℂ (selfSimilarNLS a 1 (x / Real.sqrt t)) *
    selfSimilarQ a (x / Real.sqrt t) i
  have hre : -I * (x : ℂ) / (2 * (t : ℂ)) * ((Real.sqrt t : ℂ)⁻¹ *
      starRingEnd ℂ (selfSimilarNLS a 1 (x / Real.sqrt t))) *
      selfSimilarQ a (x / Real.sqrt t) i =
      ((-(x / (2 * t * Real.sqrt t)) : ℝ) : ℂ) * I * w := by dsimp [w]; push_cast; ring
  rw [hre]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma hasDerivAt_selfSimilarFrameN_t {a t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ ↦ selfSimilarFrameN a τ x)
      (normalTimeRHS a t (selfSimilarNLS a t x) (deriv (selfSimilarNLS a t) x)
        (selfSimilarFrameT a t x) (selfSimilarFrameN a t x)) t := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hcomp := (hasDerivAt_selfSimilarQ a (x / Real.sqrt t)).scomp t (hasDerivAt_div_sqrt_t ht x)
  have heq : (fun τ ↦ selfSimilarFrameN a τ x) =ᶠ[𝓝 t] fun τ ↦ selfSimilarQ a (x / Real.sqrt τ) :=
    (lt_mem_nhds ht).mono fun _ hτ ↦ selfSimilarFrameN_of_pos a hτ x
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [(hasDerivAt_selfSimilarNLS_x a t x).deriv, selfSimilarFrameT_of_pos a ht x,
    selfSimilarFrameN_of_pos a ht x, normalTimeRHS_def, normSq_selfSimilarNLS ht x,
    mul_div_cancel₀ _ ht.ne', sub_self, zero_div, ofReal_zero, mul_zero, zero_smul, sub_zero]
  ext i
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, normalSpaceRHS_def, ofRealVec_apply,
    selfSimilarNLS_eq_inv_sqrt_mul a ht x]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hst0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqrt_ne
  rw [Complex.real_smul]; push_cast
  have hi2 : -(I * (I * (x : ℂ) / (2 * (t : ℂ)) * ((Real.sqrt t : ℂ)⁻¹ *
      selfSimilarNLS a 1 (x / Real.sqrt t)))) =
      ((x : ℂ) / (2 * (t : ℂ) * (Real.sqrt t : ℂ))) *
        selfSimilarNLS a 1 (x / Real.sqrt t) := by
    rw [show -(I * (I * (x : ℂ) / (2 * (t : ℂ)) * ((Real.sqrt t : ℂ)⁻¹ *
        selfSimilarNLS a 1 (x / Real.sqrt t)))) =
      -(I * I) * ((x : ℂ) / (2 * (t : ℂ)) * ((Real.sqrt t : ℂ)⁻¹ *
        selfSimilarNLS a 1 (x / Real.sqrt t))) by ring, Complex.I_mul_I]
    field_simp [ht0, hst0]
  rw [hi2]; ring

/-- The self-similar frame $(T_a, N_a)$ solves the full spacetime Hasimoto frame system for
`selfSimilarNLS a` at all $t > 0, x \in \mathbb{R}$. -/
theorem satisfiesHasimotoFrameSystem_selfSimilarFrame (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SatisfiesHasimotoFrameSystem a (selfSimilarNLS a)
      (selfSimilarFrameT a) (selfSimilarFrameN a) t x :=
  ⟨⟨hasDerivAt_selfSimilarFrameT_x ht x, hasDerivAt_selfSimilarFrameN_x ht x⟩,
    ht.ne', hasDerivAt_selfSimilarFrameT_t ht x, hasDerivAt_selfSimilarFrameN_t ht x⟩

/-- The self-similar tangent field $T_a$ solves the Schrödinger map $T_t = T \wedge T_{xx}$ for
all $t > 0, x \in \mathbb{R}$. -/
theorem satisfiesSchrodingerMap_selfSimilarFrame (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SatisfiesSchrodingerMap (selfSimilarFrameT a) t x :=
  satisfiesSchrodingerMap_of_satisfiesHasimotoFrameSystem
    (isOrientedOrthonormalFrame_selfSimilarFrame a ht x)
    (satisfiesHasimotoFrameSystem_selfSimilarFrame a ht x)
    (Eventually.of_forall fun y ↦ (satisfiesHasimotoFrameSystem_selfSimilarFrame a ht y).1)
    (hasDerivAt_selfSimilarNLS_x a t x).differentiableAt

private lemma tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩

private lemma tendsto_div_sqrt_zero_right {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ x / Real.sqrt t) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT_zero).const_mul_atTop hx

private lemma tendsto_div_sqrt_zero_right_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun t : ℝ ↦ x / Real.sqrt t) (𝓝[>] 0) atBot := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT_zero).const_mul_atTop_of_neg hx

/-- Small-time convergence $\lim_{t \to 0^+} T_a(t, x) = T_a(0, x)$ for all $x \neq 0$. -/
theorem tendsto_selfSimilarFrameT_zero_right (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ selfSimilarFrameT a t x) (𝓝[>] 0) (𝓝 (selfSimilarFrameT a 0 x)) := by
  have heq : (fun t ↦ selfSimilarFrameT a t x) =ᶠ[𝓝[>] 0]
      fun t ↦ selfSimilarP a (x / Real.sqrt t) :=
    eventually_nhdsWithin_of_forall fun _ ht ↦ selfSimilarFrameT_of_pos a ht x
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [selfSimilarFrameT_zero_of_neg a hx_neg]
    exact ((tendsto_selfSimilarP_atBot a).comp (tendsto_div_sqrt_zero_right_of_neg hx_neg)).congr'
      heq.symm
  · rw [selfSimilarFrameT_zero_of_pos a hx_pos.le]
    exact ((tendsto_selfSimilarP_atTop a).comp (tendsto_div_sqrt_zero_right hx_pos)).congr'
      heq.symm

/-- Small-time convergence $\lim_{t \to 0^+} e^{i \Phi(a, t, x)} N_a(t, x) =
\tilde{N}_{a, 0}(x)$ for all $x \neq 0$. -/
theorem tendsto_modulatedNormal_selfSimilarFrameN_zero_right (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ modulatedNormal a t x (selfSimilarFrameN a t x)) (𝓝[>] 0)
      (𝓝 (selfSimilarModulatedTrace a x)) := by
  have heq : (fun t ↦ modulatedNormal a t x (selfSimilarFrameN a t x)) =ᶠ[𝓝[>] 0]
      fun t ↦ modulatedNormal a 1 (x / Real.sqrt t) (selfSimilarQ a (x / Real.sqrt t)) :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      dsimp only; rw [selfSimilarFrameN_of_pos a ht x]; ext i
      simp only [modulatedNormal_apply, modulationPhase_def, Real.sqrt_one, div_one,
        abs_div, abs_of_pos (Real.sqrt_pos.mpr ht)]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [selfSimilarModulatedTrace_of_neg a hx_neg]
    exact ((tendsto_modulatedNormal_selfSimilarQ_atBot a).comp
      (tendsto_div_sqrt_zero_right_of_neg hx_neg)).congr' heq.symm
  · rw [selfSimilarModulatedTrace_of_nonneg a hx_pos.le]
    exact ((tendsto_modulatedNormal_selfSimilarQ_atTop a).comp
      (tendsto_div_sqrt_zero_right hx_pos)).congr' heq.symm

/-- The piecewise-constant self-similar trace $(T_a(0), \tilde{N}_{a, 0})$ solves the unperturbed
$t = 0$ trace ODE system (`f_hat = 0`) at all $x \neq 0$. -/
theorem satisfiesTraceSystem_selfSimilar (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    SatisfiesTraceSystem a (fun _ ↦ 0) (selfSimilarFrameT a 0)
      (selfSimilarModulatedTrace a) x := by
  refine ⟨hx, ?_, ?_⟩
  · rw [show traceTangentRHS a (fun _ ↦ 0) x (selfSimilarModulatedTrace a x) = 0 by
      ext i; simp [traceTangentRHS_def]]
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · exact (hasDerivAt_const x (selfSimilarAsymptoticTangentMinus a)).congr_of_eventuallyEq
        ((gt_mem_nhds hx_neg).mono fun _ hy ↦ selfSimilarFrameT_zero_of_neg a hy)
    · exact (hasDerivAt_const x (selfSimilarAsymptoticTangentPlus a)).congr_of_eventuallyEq
        ((lt_mem_nhds hx_pos).mono fun _ hy ↦ selfSimilarFrameT_zero_of_pos a hy.le)
  · rw [show traceNormalRHS a (fun _ ↦ 0) x (selfSimilarFrameT a 0 x) = 0 by
      ext i; simp [traceNormalRHS_def]]
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · exact (hasDerivAt_const x (selfSimilarAsymptoticNormalMinus a)).congr_of_eventuallyEq
        ((gt_mem_nhds hx_neg).mono fun _ hy ↦ selfSimilarModulatedTrace_of_neg a hy)
    · exact (hasDerivAt_const x (selfSimilarAsymptoticNormalPlus a)).congr_of_eventuallyEq
        ((lt_mem_nhds hx_pos).mono fun _ hy ↦ selfSimilarModulatedTrace_of_nonneg a hy.le)

/-- Piecewise linear polygonal corner filament $\chi_0(x) = x A_+$ ($x > 0$), $x A_-$ ($x < 0$),
and $\chi_0(0) = 0$. -/
noncomputable def selfSimilarCornerCurve (A_plus A_minus : Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  if 0 < x then x • A_plus else if x < 0 then x • A_minus else 0

/-- Definitional unfolding of `selfSimilarCornerCurve`. -/
lemma selfSimilarCornerCurve_def (A_plus A_minus : Fin 3 → ℝ) (x : ℝ) :
    selfSimilarCornerCurve A_plus A_minus x =
      if 0 < x then x • A_plus else if x < 0 then x • A_minus else 0 := rfl

/-- Evaluation of `selfSimilarCornerCurve` on `x > 0`. -/
lemma selfSimilarCornerCurve_of_pos (A_plus A_minus : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    selfSimilarCornerCurve A_plus A_minus x = x • A_plus := by simp [selfSimilarCornerCurve, hx]

/-- Evaluation of `selfSimilarCornerCurve` on `x < 0`. -/
lemma selfSimilarCornerCurve_of_neg (A_plus A_minus : Fin 3 → ℝ) {x : ℝ} (hx : x < 0) :
    selfSimilarCornerCurve A_plus A_minus x = x • A_minus := by
  simp [selfSimilarCornerCurve, not_lt.mpr hx.le, hx]

@[simp] lemma selfSimilarCornerCurve_zero (A_plus A_minus : Fin 3 → ℝ) :
    selfSimilarCornerCurve A_plus A_minus 0 = 0 := by simp [selfSimilarCornerCurve]

/-- Global continuity of the polygonal corner curve `selfSimilarCornerCurve`. -/
lemma continuous_selfSimilarCornerCurve (A_plus A_minus : Fin 3 → ℝ) :
    Continuous (selfSimilarCornerCurve A_plus A_minus) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuous_id.smul continuous_const).continuousAt.congr
      ((gt_mem_nhds hx).mono fun _ hy ↦ (selfSimilarCornerCurve_of_neg A_plus A_minus hy).symm)
  · rw [ContinuousAt, selfSimilarCornerCurve_zero, tendsto_pi_nhds]; intro i
    refine squeeze_zero_norm (fun y ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const (max |A_plus i| |A_minus i|))
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [selfSimilarCornerCurve_of_neg A_plus A_minus hy, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg y)
    · simp
    · rw [selfSimilarCornerCurve_of_pos A_plus A_minus hy, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg y)
  · exact (continuous_id.smul continuous_const).continuousAt.congr
      ((lt_mem_nhds hx).mono fun _ hy ↦ (selfSimilarCornerCurve_of_pos A_plus A_minus hy).symm)

/-- Pointwise derivative `A_plus` of `selfSimilarCornerCurve` for `x > 0`. -/
lemma hasDerivAt_selfSimilarCornerCurve_of_pos (A_plus A_minus : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (selfSimilarCornerCurve A_plus A_minus) A_plus x :=
  (by simpa using (hasDerivAt_id x).smul_const A_plus :
    HasDerivAt (fun y : ℝ ↦ y • A_plus) A_plus x).congr_of_eventuallyEq
    ((lt_mem_nhds hx).mono fun _ hy ↦ selfSimilarCornerCurve_of_pos A_plus A_minus hy)

/-- Pointwise derivative `A_minus` of `selfSimilarCornerCurve` for `x < 0`. -/
lemma hasDerivAt_selfSimilarCornerCurve_of_neg (A_plus A_minus : Fin 3 → ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (selfSimilarCornerCurve A_plus A_minus) A_minus x :=
  (by simpa using (hasDerivAt_id x).smul_const A_minus :
    HasDerivAt (fun y : ℝ ↦ y • A_minus) A_minus x).congr_of_eventuallyEq
    ((gt_mem_nhds hx).mono fun _ hy ↦ selfSimilarCornerCurve_of_neg A_plus A_minus hy)

/-- Whenever $A_+ \neq A_-$, the corner curve fails differentiability at the vertex $x = 0$. -/
theorem not_differentiableAt_selfSimilarCornerCurve_zero {A_plus A_minus : Fin 3 → ℝ}
    (hne : A_plus ≠ A_minus) :
    ¬DifferentiableAt ℝ (selfSimilarCornerCurve A_plus A_minus) 0 := by
  intro hdiff
  set v := deriv (selfSimilarCornerCurve A_plus A_minus) 0
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (selfSimilarCornerCurve A_plus A_minus t -
      selfSimilarCornerCurve A_plus A_minus 0)) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  have hv_plus : v = A_plus := tendsto_nhds_unique
    ((hslope.mono_left (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne')).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ by
        rw [selfSimilarCornerCurve_of_pos A_plus A_minus ht, selfSimilarCornerCurve_zero, sub_zero,
          smul_smul, inv_mul_cancel₀ ht.ne', one_smul])) tendsto_const_nhds
  have hv_minus : v = A_minus := tendsto_nhds_unique
    ((hslope.mono_left (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦ ht.ne)).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦ by
        rw [selfSimilarCornerCurve_of_neg A_plus A_minus ht, selfSimilarCornerCurve_zero, sub_zero,
          smul_smul, inv_mul_cancel₀ ht.ne, one_smul])) tendsto_const_nhds
  exact hne (hv_plus.symm.trans hv_minus)

/-- Integrated self-similar curve profile
$G_a(s) = s P_a(s) + 2 (P_a(s) \wedge P_a'(s))$. -/
noncomputable def selfSimilarProfileG (a s : ℝ) : Fin 3 → ℝ :=
  s • selfSimilarP a s + (2 : ℝ) • (selfSimilarP a s ⨯₃ deriv (selfSimilarP a) s)

/-- Definitional unfolding of `selfSimilarProfileG`. -/
theorem selfSimilarProfileG_def (a s : ℝ) :
    selfSimilarProfileG a s =
      s • selfSimilarP a s + (2 : ℝ) • (selfSimilarP a s ⨯₃ deriv (selfSimilarP a) s) := rfl

private lemma cross_imVec_of_isOriented {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (hor : IsOrientedOrthonormalFrame T N) (c : ℂ) :
    T ⨯₃ imVec (c • N) = -reVec (c • N) := by
  rw [imVec_smul, reVec_smul, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
    hor.cross_imVec, hor.cross_reVec, smul_neg]
  ext i; simp; ring

/-- First derivative $G_a'(s) = P_a(s)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_selfSimilarProfileG (a s : ℝ) :
    HasDerivAt (selfSimilarProfileG a) (selfSimilarP a s) s := by
  have hP := hasDerivAt_selfSimilarP a s
  have hP' : HasDerivAt (selfSimilarP a) (deriv (selfSimilarP a) s) s := by
    simpa only [hP.deriv] using hP
  have hsum := ((hasDerivAt_id s).smul hP').add
    ((hasDerivAt_crossProduct hP' (hasDerivAt_deriv_selfSimilarP a s)).const_smul (2 : ℝ))
  refine hsum.congr_deriv ?_
  have hcancel : selfSimilarP a s ⨯₃
      ((s / 2) • imVec (starRingEnd ℂ (selfSimilarNLS a 1 s) • selfSimilarQ a s) -
        a ^ 2 • selfSimilarP a s) = -(s / 2) • deriv (selfSimilarP a) s := by
    rw [LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul, cross_self, smul_zero, sub_zero,
      cross_imVec_of_isOriented (isOrientedOrthonormalFrame_selfSimilarP_Q a s),
      show deriv (selfSimilarP a) s = reVec (starRingEnd ℂ (selfSimilarNLS a 1 s) •
        selfSimilarQ a s) from by rw [hP.deriv, tangentSpaceRHS_def]]
    ext i; simp; ring
  rw [one_smul, cross_self, zero_add, hcancel]
  ext i; simp; ring

/-- Integrated self-similar binormal-flow filament curve $\chi_a(t, x)$. -/
noncomputable def selfSimilarCurve (a t x : ℝ) : Fin 3 → ℝ :=
  if 0 < t then Real.sqrt t • selfSimilarProfileG a (x / Real.sqrt t)
  else if t < 0 then Real.sqrt (-t) • selfSimilarProfileG a (-x / Real.sqrt (-t))
  else selfSimilarCornerCurve (selfSimilarAsymptoticTangentPlus a)
    (selfSimilarAsymptoticTangentMinus a) x

/-- Definitional unfolding of `selfSimilarCurve`. -/
theorem selfSimilarCurve_def (a t x : ℝ) :
    selfSimilarCurve a t x =
      if 0 < t then Real.sqrt t • selfSimilarProfileG a (x / Real.sqrt t)
      else if t < 0 then Real.sqrt (-t) • selfSimilarProfileG a (-x / Real.sqrt (-t))
      else selfSimilarCornerCurve (selfSimilarAsymptoticTangentPlus a)
        (selfSimilarAsymptoticTangentMinus a) x := rfl

@[simp] theorem selfSimilarCurve_zero (a x : ℝ) :
    selfSimilarCurve a 0 x = selfSimilarCornerCurve (selfSimilarAsymptoticTangentPlus a)
      (selfSimilarAsymptoticTangentMinus a) x := by
  simp [selfSimilarCurve]

/-- For $t > 0$, $\partial_x \chi_a(t, x) = T_a(t, x)$. -/
theorem hasDerivAt_selfSimilarCurve_x_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (selfSimilarCurve a t) (selfSimilarFrameT a t x) x := by
  have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
    simpa [div_eq_mul_inv, one_mul] using (hasDerivAt_id x).div_const (Real.sqrt t)
  have hsmul := ((hasDerivAt_selfSimilarProfileG a (x / Real.sqrt t)).scomp x hdiv).const_smul
    (Real.sqrt t)
  rw [smul_smul, mul_inv_cancel₀ hsqrt, one_smul, ← selfSimilarFrameT_of_pos a ht x] at hsmul
  rwa [show selfSimilarCurve a t = fun y ↦ Real.sqrt t • selfSimilarProfileG a (y / Real.sqrt t)
    from funext fun y ↦ by simp [selfSimilarCurve, ht]]

/-- Arclength parametrization $|\partial_x \chi_a(t, x)|^2 = 1$ for $t > 0$. -/
theorem isArclengthParametrized_selfSimilarCurve_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    IsArclengthParametrized (selfSimilarCurve a t) := fun x ↦ by
  rw [(hasDerivAt_selfSimilarCurve_x_of_pos a ht x).deriv]
  exact (isOrientedOrthonormalFrame_selfSimilarFrame a ht x).isOrthonormalFrame.dotProduct_self

/-- $\chi_a$ solves the Da Rios binormal flow $\partial_t \chi_a = \partial_x \chi_a \wedge
\partial_x^2 \chi_a$ at all $t > 0, x \in \mathbb{R}$. -/
theorem satisfiesBinormalFlow_selfSimilarCurve_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SatisfiesBinormalFlow (selfSimilarCurve a) t x := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hGx_deriv := hasDerivAt_selfSimilarCurve_x_of_pos a ht
  have hder_eq : deriv (selfSimilarCurve a t) = selfSimilarFrameT a t :=
    funext fun y ↦ (hGx_deriv y).deriv
  have hGxx := hasDerivAt_selfSimilarFrameT_x (a := a) ht x
  rw [← hder_eq] at hGxx
  have hdt : HasDerivAt (fun τ ↦ selfSimilarCurve a τ x)
      ((2 * Real.sqrt t)⁻¹ • (selfSimilarProfileG a (x / Real.sqrt t) -
        (x / Real.sqrt t) • selfSimilarP a (x / Real.sqrt t))) t := by
    have hdiv := (hasDerivAt_div_sqrt_t ht x).congr_deriv (by
      rw [show -(x / (2 * t * Real.sqrt t)) = -((2 * Real.sqrt t ^ 2)⁻¹ * (x / Real.sqrt t)) by
        rw [Real.sq_sqrt ht.le]; field_simp])
    have hprod := (Real.hasDerivAt_sqrt ht.ne').smul
      ((hasDerivAt_selfSimilarProfileG a (x / Real.sqrt t)).scomp t hdiv)
    have hcoeff : Real.sqrt t * -((2 * Real.sqrt t ^ 2)⁻¹ * (x / Real.sqrt t)) =
        -((2 * Real.sqrt t)⁻¹ * (x / Real.sqrt t)) := by field_simp
    have halg : Real.sqrt t • ((-((2 * Real.sqrt t ^ 2)⁻¹ * (x / Real.sqrt t))) •
          selfSimilarP a (x / Real.sqrt t)) +
          (1 / (2 * Real.sqrt t)) • selfSimilarProfileG a (x / Real.sqrt t) =
        (2 * Real.sqrt t)⁻¹ • (selfSimilarProfileG a (x / Real.sqrt t) -
          (x / Real.sqrt t) • selfSimilarP a (x / Real.sqrt t)) := by
      rw [add_comm, one_div, smul_sub, smul_smul, smul_smul, hcoeff, neg_smul, ← sub_eq_add_neg]
    exact (hprod.congr_deriv halg).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun _ hτ ↦ by simp [selfSimilarCurve, hτ])
  refine ⟨hdt.differentiableAt, (hGx_deriv x).differentiableAt, hGxx.differentiableAt, ?_⟩
  rw [hdt.deriv, binormalFlowRHS_def, (hGx_deriv x).deriv, hGxx.deriv,
    selfSimilarFrameT_of_pos a ht x, selfSimilarFrameN_of_pos a ht x]
  set s := x / Real.sqrt t
  have hode : selfSimilarProfileG a s - s • selfSimilarP a s =
      (2 : ℝ) • (selfSimilarP a s ⨯₃ deriv (selfSimilarP a) s) := by simp [selfSimilarProfileG]
  have hRHS : tangentSpaceRHS (selfSimilarNLS a t x) (selfSimilarQ a s) =
      (Real.sqrt t)⁻¹ • deriv (selfSimilarP a) s := by
    rw [(hasDerivAt_selfSimilarP a s).deriv]
    ext i; simp [selfSimilarNLS_eq_inv_sqrt_mul a ht x, tangentSpaceRHS_def]; ring
  rw [hode, hRHS, smul_smul, mul_inv, LinearMap.map_smul]; congr 1; ring

private lemma norm_cross_le {u v : Fin 3 → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ i, |u i| ≤ A) (hv : ∀ i, |v i| ≤ B) : ‖u ⨯₃ v‖ ≤ 2 * (A * B) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  fin_cases i <;> simp only [cross_apply, Real.norm_eq_abs] <;>
    refine (abs_sub _ _).trans ?_ <;> rw [abs_mul, abs_mul]
  · nlinarith [hu 1, hu 2, hv 1, hv 2, abs_nonneg (u 1), abs_nonneg (u 2),
      abs_nonneg (v 1), abs_nonneg (v 2)]
  · nlinarith [hu 0, hu 2, hv 0, hv 2, abs_nonneg (u 0), abs_nonneg (u 2),
      abs_nonneg (v 0), abs_nonneg (v 2)]
  · nlinarith [hu 0, hu 1, hv 0, hv 1, abs_nonneg (u 0), abs_nonneg (u 1),
      abs_nonneg (v 0), abs_nonneg (v 1)]

/-- Small-time convergence $\lim_{t \to 0^+} \chi_a(t, x) = \chi_a(0, x)$ for all $x \neq 0$. -/
theorem tendsto_selfSimilarCurve_zero_right (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ selfSimilarCurve a t x) (𝓝[>] 0) (𝓝 (selfSimilarCurve a 0 x)) := by
  have heq : (fun t ↦ selfSimilarCurve a t x) =ᶠ[𝓝[>] 0]
      fun t ↦ x • selfSimilarP a (x / Real.sqrt t) +
        (2 * Real.sqrt t) • (selfSimilarP a (x / Real.sqrt t) ⨯₃
          deriv (selfSimilarP a) (x / Real.sqrt t)) :=
    eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ by
      have ht' : 0 < t := ht
      simp [selfSimilarCurve, ht', selfSimilarProfileG, smul_add, smul_smul,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht').ne', mul_comm (Real.sqrt t) 2]
  have hcross_bound :
      ∀ s : ℝ, ‖selfSimilarP a s ⨯₃ deriv (selfSimilarP a) s‖ ≤ 2 * |a| := fun s ↦ by
    have hor := isOrthonormalFrame_selfSimilarP_Q a s
    refine (norm_cross_le zero_le_one (abs_nonneg a) (fun i ↦ ?_) (fun i ↦ ?_)).trans_eq (by ring)
    · have hsq : selfSimilarP a s i ^ 2 ≤ 1 := by
        linarith [hor.sq_add_normSq_eq_one i, Complex.normSq_nonneg (selfSimilarQ a s i)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [(hasDerivAt_selfSimilarP a s).deriv, tangentSpaceRHS_def, reVec_apply]
      dsimp only [Pi.smul_apply, smul_eq_mul]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_selfSimilarNLS_one]
      have hQ_sq : ‖selfSimilarQ a s i‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        linarith [hor.sq_add_normSq_eq_one i, sq_nonneg (selfSimilarP a s i)]
      exact mul_le_of_le_one_right (abs_nonneg a) (by nlinarith [norm_nonneg (selfSimilarQ a s i)])
  have hrem_bound : ∀ t : ℝ,
      ‖(2 * Real.sqrt t) • (selfSimilarP a (x / Real.sqrt t) ⨯₃
        deriv (selfSimilarP a) (x / Real.sqrt t))‖ ≤ 2 * Real.sqrt t * (2 * |a|) := fun t ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hcross_bound _) (by positivity)
  have hrem_zero : Tendsto (fun t ↦ (2 * Real.sqrt t) •
      (selfSimilarP a (x / Real.sqrt t) ⨯₃ deriv (selfSimilarP a) (x / Real.sqrt t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm'
      (eventually_nhdsWithin_of_forall fun t _ ↦ hrem_bound t)
      (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h0).mul_const (2 * |a|))
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [show selfSimilarCurve a 0 x = x • selfSimilarAsymptoticTangentMinus a by
      simp [selfSimilarCurve, selfSimilarCornerCurve_of_neg _ _ hx_neg]]
    simpa using (tendsto_const_nhds.smul
      ((tendsto_selfSimilarP_atBot a).comp (tendsto_div_sqrt_zero_right_of_neg hx_neg)) |>.add
      hrem_zero).congr' heq.symm
  · rw [show selfSimilarCurve a 0 x = x • selfSimilarAsymptoticTangentPlus a by
      simp [selfSimilarCurve, selfSimilarCornerCurve_of_pos _ _ hx_pos]]
    simpa using (tendsto_const_nhds.smul
      ((tendsto_selfSimilarP_atTop a).comp (tendsto_div_sqrt_zero_right hx_pos)) |>.add
      hrem_zero).congr' heq.symm

end SelfSimilarAsymptoticsAndGeometry

end VortexFilament
