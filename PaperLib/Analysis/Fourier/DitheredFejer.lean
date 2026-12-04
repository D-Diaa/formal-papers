module

public import PaperLib.NumericalAnalysis.SphericalDesign.ValleePoussin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact

/-!
# Dithered Trigonometric Fejér Kernels, Uniform Windowing, and Jensen Ratio Bounds

This module defines the dithered (frequency-averaged) trigonometric Fejér kernel
$$K_{p, w}(\gamma, \Delta E) = \int_{\mathbb{R}} w(u)\, K_p\bigl((\gamma + u)\,\Delta E\bigr)\,du$$
for an integrable weight $w : \mathbb{R} \to \mathbb{R}$, establishes its Fourier cosine expansion
and Fourier-analytic upper bound, proves Riemann--Lebesgue off-peak decay along `cocompact ℝ`,
derives explicit logarithmic bounds for the uniform dithering window
$w_\Gamma = (2\Gamma)^{-1} \mathbf{1}_{[-\Gamma, \Gamma]}$, and establishes supporting-line
convexity / Jensen lower bounds for dithered weighted Fejér ratios, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Fourier.ditheredTrigFejerKernel`: dithered trigonometric Fejér kernel averaged against
  `w`.
* `PaperLib.Fourier.uniformDitherWindow`: uniform dithering probability density
  `(2Γ)⁻¹ 1_{[-Γ, Γ]}` on `ℝ`.

## Main results

* `PaperLib.Fourier.ditheredTrigFejerKernel_nonneg`,
  `PaperLib.Fourier.ditheredTrigFejerKernel_zero`,
  `PaperLib.Fourier.ditheredTrigFejerKernel_le`: nonnegativity, exact peak value `p + 1` at
  `ΔE = 0`, and global upper bound `p + 1`.
* `PaperLib.Fourier.ditheredTrigFejerKernel_eq_fourier_sum`,
  `PaperLib.Fourier.ditheredTrigFejerKernel_le_fourier_bound`: Fourier cosine expansion and
  Fourier-transform modulus upper bound.
* `PaperLib.Fourier.tendsto_ditheredTrigFejerKernel_fourier_zero`: Riemann--Lebesgue off-peak decay
  showing `ditheredTrigFejerKernel p w γ ΔE ≤ 1 + ε` eventually along `cocompact ℝ` in `ΔE`.
* `PaperLib.Fourier.integrable_uniformDitherWindow`,
  `PaperLib.Fourier.integral_uniformDitherWindow`,
  `PaperLib.Fourier.fourier_uniformDitherWindow_eq`,
  `PaperLib.Fourier.norm_fourier_uniformDitherWindow_le`,
  `PaperLib.Fourier.ditheredTrigFejerKernel_uniformWindow_le`: Fourier transform and explicit
  `1 + 2 * log (p + 1) / (Γ * g)` off-peak bound for `|ΔE| ≥ g > 0`.
* `PaperLib.Fourier.ditheredWeightedFejer_ratio_ge`,
  `PaperLib.Fourier.ditheredWeightedFejer_ratio_ge_of_mainLobe`,
  `PaperLib.Fourier.ditheredWeightedFejer_ratio_ge_uniformWindow`: supporting-line convexity /
  Jensen ratio inequalities for dithered weighted Fejér ensembles.

## References

* P. L. Butzer and R. J. Nessel, *Fourier Analysis and Approximation*, Birkhäuser (1971),
  doi:10.1007/978-3-0348-7448-9.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press (2004),
  doi:10.1017/cbo9781139165372.
* A. Zygmund, *Trigonometric Series*, Cambridge University Press (2003, orig. 1959),
  doi:10.1017/cbo9781316036587.
* H. Bohman, *Approximate Fourier analysis of distribution functions*, Arkiv för Matematik **4**
  (1961), no. 2–3, 99–157, doi:10.1007/bf02592003.

## Tags

Fejér kernel, frequency dithering, Riemann-Lebesgue lemma, Jensen inequality
-/

public section

open Complex Filter Finset MeasureTheory PaperLib.Quadrature
open scoped FourierTransform Interval Real Topology

namespace PaperLib.Fourier

section DitheredKernel

/-- Dithered trigonometric Fejér kernel
`K_{p, w}(γ, ΔE) = ∫ u, w u * trigFejerKernel (p + 1) ((γ + u) * ΔE)`. -/
noncomputable def ditheredTrigFejerKernel (p : ℕ) (w : ℝ → ℝ) (γ ΔE : ℝ) : ℝ :=
  ∫ u : ℝ, w u * trigFejerKernel (p + 1) ((γ + u) * ΔE)

/-- Defining equation for `PaperLib.Fourier.ditheredTrigFejerKernel`. -/
theorem ditheredTrigFejerKernel_def (p : ℕ) (w : ℝ → ℝ) (γ ΔE : ℝ) :
    ditheredTrigFejerKernel p w γ ΔE =
      ∫ u : ℝ, w u * trigFejerKernel (p + 1) ((γ + u) * ΔE) := by
  rfl

/-- Nonnegativity of `PaperLib.Fourier.ditheredTrigFejerKernel` for nonnegative weights `w`. -/
theorem ditheredTrigFejerKernel_nonneg (p : ℕ) {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u) (γ ΔE : ℝ) :
    0 ≤ ditheredTrigFejerKernel p w γ ΔE :=
  MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hw u) (trigFejerKernel_nonneg (p + 1) _)

/-- Exact peak value `ditheredTrigFejerKernel p w γ 0 = (p : ℝ) + 1` when `∫ u, w u = 1`. -/
theorem ditheredTrigFejerKernel_zero (p : ℕ) {w : ℝ → ℝ} (hw_int : ∫ u, w u = 1) (γ : ℝ) :
    ditheredTrigFejerKernel p w γ 0 = (p : ℝ) + 1 := by
  rw [ditheredTrigFejerKernel_def]
  simp only [mul_zero, trigFejerKernel_zero_right, MeasureTheory.integral_mul_const, hw_int,
    one_mul]
  push_cast
  rfl

private lemma integrable_mul_trigFejerKernel (p : ℕ) {w : ℝ → ℝ} (hw_intble : Integrable w)
    (γ ΔE : ℝ) :
    Integrable fun u : ℝ ↦ w u * trigFejerKernel (p + 1) ((γ + u) * ΔE) := by
  refine (hw_intble.bdd_mul (c := (p : ℝ) + 1) ?_ (Filter.Eventually.of_forall fun u ↦ ?_)).congr
    (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  · exact ((continuous_trigFejerKernel (p + 1)).comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (trigFejerKernel_nonneg (p + 1) _)]
    exact (trigFejerKernel_le (p + 1) _).trans_eq (by push_cast; rfl)

/-- Global upper bound `ditheredTrigFejerKernel p w γ ΔE ≤ (p : ℝ) + 1` for an integrable
probability weight `w`. -/
theorem ditheredTrigFejerKernel_le (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (γ ΔE : ℝ) :
    ditheredTrigFejerKernel p w γ ΔE ≤ (p : ℝ) + 1 := by
  rw [ditheredTrigFejerKernel_def]
  have hle : ∫ u : ℝ, w u * trigFejerKernel (p + 1) ((γ + u) * ΔE) ≤
      ∫ u : ℝ, w u * ((p : ℝ) + 1) :=
    MeasureTheory.integral_mono (integrable_mul_trigFejerKernel p hw_intble γ ΔE)
      (hw_intble.mul_const _) fun u ↦
      mul_le_mul_of_nonneg_left ((trigFejerKernel_le (p + 1) _).trans_eq (by push_cast; rfl))
        (hw_nonneg u)
  rwa [MeasureTheory.integral_mul_const, hw_int, one_mul] at hle

end DitheredKernel

section FourierAndRiemannLebesgue

private lemma integrable_mul_cos_linear {w : ℝ → ℝ} (hw_intble : Integrable w) (a b : ℝ) :
    Integrable fun u : ℝ ↦ w u * Real.cos (a * u + b) := by
  refine (hw_intble.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun u ↦ ?_)).congr
    (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  · exact (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

private lemma integrable_ofReal_mul_exp {w : ℝ → ℝ} (hw_intble : Integrable w) (a b : ℝ) :
    Integrable fun u : ℝ ↦
      (w u : ℂ) * Complex.exp (Complex.I * ((a * u + b : ℝ) : ℂ)) := by
  refine (hw_intble.ofReal.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun u ↦ ?_)).congr
    (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Fourier cosine expansion of `PaperLib.Fourier.ditheredTrigFejerKernel`. -/
theorem ditheredTrigFejerKernel_eq_fourier_sum (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (γ ΔE : ℝ) :
    ditheredTrigFejerKernel p w γ ΔE =
      (∫ u : ℝ, w u) +
        2 * ∑ k ∈ Finset.Icc 1 p,
          (1 - (k : ℝ) / ((p : ℝ) + 1)) *
            ∫ u : ℝ, w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE)) := by
  rw [ditheredTrigFejerKernel_def]
  have hexp : ∀ u : ℝ, w u * trigFejerKernel (p + 1) ((γ + u) * ΔE) =
      w u + ∑ k ∈ Finset.Icc 1 p,
        ((2 : ℝ) * (1 - (k : ℝ) / ((p : ℝ) + 1))) *
          (w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE))) := fun u ↦ by
    rw [trigFejerKernel_eq_sum_cos_succ p ((γ + u) * ΔE), mul_add, mul_one, Finset.mul_sum,
      Finset.mul_sum]
    exact congrArg (w u + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hint_term : ∀ k ∈ Finset.Icc 1 p,
      Integrable fun u : ℝ ↦
        ((2 : ℝ) * (1 - (k : ℝ) / ((p : ℝ) + 1))) *
          (w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE))) := by
    intro k _
    have hcos : Integrable fun u : ℝ ↦ w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE)) := by
      simpa only [show ∀ u : ℝ, (k : ℝ) * ((γ + u) * ΔE) = ((k : ℝ) * ΔE) * u + (k : ℝ) * γ * ΔE
        by intro u; ring] using
        integrable_mul_cos_linear hw_intble ((k : ℝ) * ΔE) ((k : ℝ) * γ * ΔE)
    exact hcos.const_mul _
  simp_rw [hexp]
  rw [MeasureTheory.integral_add hw_intble (MeasureTheory.integrable_finsetSum _ hint_term),
    MeasureTheory.integral_finsetSum _ hint_term, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]; ring

/-- Fourier-analytic upper bound for `PaperLib.Fourier.ditheredTrigFejerKernel` in terms of the
Fourier transform of `w` (valid for any integrable `w` with unit integral). -/
theorem ditheredTrigFejerKernel_le_fourier_bound (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_int : ∫ u, w u = 1) (γ ΔE : ℝ) :
    ditheredTrigFejerKernel p w γ ΔE ≤
      1 + 2 * ∑ k ∈ Finset.Icc 1 p,
        (1 - (k : ℝ) / ((p : ℝ) + 1)) *
          ‖∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖ := by
  rw [ditheredTrigFejerKernel_eq_fourier_sum p hw_intble γ ΔE, hw_int]
  gcongr with k hk
  · rw [Finset.mem_Icc] at hk
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast Nat.le_succ_of_le hk.2))
  · set Ik : ℂ := ∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))
    set φ : ℂ := Complex.exp (Complex.I * (k : ℂ) * (γ : ℂ) * (ΔE : ℂ))
    have hφ_int : φ * Ik =
        ∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ)) := by
      dsimp only [Ik]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [φ]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hint_c' : Integrable fun u : ℝ ↦
        (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ)) := by
      simpa only [show ∀ u : ℝ, Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ) =
          Complex.I * ((((k : ℝ) * ΔE) * u + (k : ℝ) * γ * ΔE : ℝ) : ℂ) by
        intro u; push_cast; ring] using
        integrable_ofReal_mul_exp hw_intble ((k : ℝ) * ΔE) ((k : ℝ) * γ * ΔE)
    have hcomm := Complex.reCLM.integral_comp_comm hint_c'
    change ∫ u : ℝ, Complex.reCLM
        ((w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ))) =
        (∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ))).re
      at hcomm
    have hre : (φ * Ik).re = ∫ u : ℝ, w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE)) := by
      rw [hφ_int, ← hcomm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [Complex.reCLM_apply]
      rw [show Complex.I * (k : ℂ) * (((γ + u) * ΔE : ℝ) : ℂ) =
            (((k : ℝ) * ((γ + u) * ΔE) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hnorm_φ : ‖φ‖ = 1 := by
      dsimp only [φ]
      rw [show Complex.I * (k : ℂ) * (γ : ℂ) * (ΔE : ℂ) =
          (((k : ℝ) * γ * ΔE : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ∫ u : ℝ, w u * Real.cos ((k : ℝ) * ((γ + u) * ΔE))
        = (φ * Ik).re := hre.symm
      _ ≤ ‖φ * Ik‖ := Complex.re_le_norm _
      _ = ‖φ‖ * ‖Ik‖ := norm_mul _ _
      _ = ‖Ik‖ := by rw [hnorm_φ, one_mul]

private lemma tendsto_cocompact_mul_left₀ {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ c * x) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop, ← Filter.comap_abs_atTop, Filter.tendsto_comap_iff]
  have habs : (abs ∘ fun x : ℝ ↦ c * x) = fun x : ℝ ↦ |c| * |x| := funext fun x ↦ abs_mul c x
  rw [habs]
  exact (tendsto_const_nhds.pos_mul_atTop (abs_pos.mpr hc) Filter.tendsto_id).comp
    Filter.tendsto_comap

/-- Riemann--Lebesgue off-peak decay for `PaperLib.Fourier.ditheredTrigFejerKernel`: for any
integrable `w` with unit integral and every `ε > 0`,
`ditheredTrigFejerKernel p w γ ΔE ≤ 1 + ε` eventually along `cocompact ℝ` in `ΔE`. -/
theorem tendsto_ditheredTrigFejerKernel_fourier_zero (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_int : ∫ u, w u = 1) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ΔE : ℝ in cocompact ℝ, ditheredTrigFejerKernel p w γ ΔE ≤ 1 + ε := by
  have hterm_lim : ∀ k ∈ Finset.Icc 1 p,
      Tendsto
        (fun ΔE : ℝ ↦
          (1 - (k : ℝ) / ((p : ℝ) + 1)) *
            ‖∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖)
        (cocompact ℝ) (𝓝 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : -((k : ℝ) / (2 * Real.pi)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hk_ne (by positivity))
    have hRL := (Real.tendsto_integral_exp_smul_cocompact (fun u : ℝ ↦ (w u : ℂ))).comp
      (tendsto_cocompact_mul_left₀ hc_ne)
    have hcongr (ΔE : ℝ) :
        (∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))) =
          ∫ v : ℝ, 𝐞 (-(v * (-((k : ℝ) / (2 * Real.pi)) * ΔE))) • (w v : ℂ) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, mul_comm (w u : ℂ)]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    have hnorm : Tendsto
        (fun ΔE : ℝ ↦
          ‖∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖)
        (cocompact ℝ) (𝓝 0) := by
      simpa only [Function.comp_def, hcongr, norm_zero] using hRL.norm
    simpa only [mul_zero] using hnorm.const_mul (1 - (k : ℝ) / ((p : ℝ) + 1))
  have hsum_lim : Tendsto
      (fun ΔE : ℝ ↦
        2 * ∑ k ∈ Finset.Icc 1 p,
          (1 - (k : ℝ) / ((p : ℝ) + 1)) *
            ‖∫ u : ℝ, (w u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖)
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum (Finset.Icc 1 p) hterm_lim).const_mul 2
  filter_upwards [hsum_lim.eventually (gt_mem_nhds hε)] with ΔE hΔE
  exact (ditheredTrigFejerKernel_le_fourier_bound p hw_intble hw_int γ ΔE).trans (by linarith)

end FourierAndRiemannLebesgue

section UniformDitheringWindow

/-- Uniform dithering probability density `(2Γ)⁻¹ 1_{[-Γ, Γ]}` on `ℝ`. -/
noncomputable def uniformDitherWindow (Γ : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-Γ) Γ) (fun _ ↦ 1 / (2 * Γ))

/-- Defining equation for `PaperLib.Fourier.uniformDitherWindow`. -/
theorem uniformDitherWindow_def (Γ : ℝ) :
    uniformDitherWindow Γ = Set.indicator (Set.Icc (-Γ) Γ) (fun _ ↦ 1 / (2 * Γ)) := by
  rfl

/-- Nonnegativity of `PaperLib.Fourier.uniformDitherWindow Γ` when `0 ≤ Γ`. -/
theorem uniformDitherWindow_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) (u : ℝ) :
    0 ≤ uniformDitherWindow Γ u := by
  rw [uniformDitherWindow_def]
  exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u

/-- Integrability of `PaperLib.Fourier.uniformDitherWindow Γ` on `ℝ` for every `Γ : ℝ`. -/
theorem integrable_uniformDitherWindow (Γ : ℝ) : Integrable (uniformDitherWindow Γ) := by
  rw [uniformDitherWindow_def, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (measure_Icc_lt_top.ne)

/-- Unit `L¹(ℝ)` normalization `∫ u, uniformDitherWindow Γ u = 1` for `0 < Γ`. -/
theorem integral_uniformDitherWindow {Γ : ℝ} (hΓ : 0 < Γ) :
    ∫ u : ℝ, uniformDitherWindow Γ u = 1 := by
  rw [uniformDitherWindow_def, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
    show Γ - -Γ = 2 * Γ by ring]
  field_simp [hΓ.ne']

/-- Exact Fourier transform of `PaperLib.Fourier.uniformDitherWindow Γ` at nonzero frequency
`ξ`. -/
theorem fourier_uniformDitherWindow_eq {Γ : ℝ} (hΓ : 0 < Γ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ u : ℝ, (uniformDitherWindow Γ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) =
      ((Real.sin (ξ * Γ) / (Γ * ξ) : ℝ) : ℂ) := by
  have hind : (fun u : ℝ ↦
      (uniformDitherWindow Γ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) =
      Set.indicator (Set.Icc (-Γ) Γ)
        (fun u : ℝ ↦ ((1 / (2 * Γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) := by
    ext u; rw [uniformDitherWindow_def]
    by_cases hu : u ∈ Set.Icc (-Γ) Γ <;> simp [hu]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Γ ≤ Γ),
    intervalIntegral.integral_const_mul]
  have hcongr : ∫ u in (-Γ)..Γ, Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) =
      ∫ u in (-Γ)..Γ, Complex.exp (((ξ * u : ℝ) : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun u _ ↦ by congr 1; push_cast; ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) hξ (a := -Γ) (b := Γ),
    show ξ * -Γ = -(ξ * Γ) by ring, integral_exp_mul_I_eq_sin, Complex.real_smul]
  push_cast
  field_simp [hΓ.ne', hξ]

/-- Fourier decay bound `‖∫ u, uniformDitherWindow Γ u * exp (I * ξ * u)‖ ≤ 1 / (Γ * |ξ|)` for
`0 < Γ` and `ξ ≠ 0`. -/
theorem norm_fourier_uniformDitherWindow_le {Γ : ℝ} (hΓ : 0 < Γ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ u : ℝ, (uniformDitherWindow Γ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤
      1 / (Γ * |ξ|) := by
  rw [fourier_uniformDitherWindow_eq hΓ hξ, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_pos hΓ]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private lemma sum_fejer_weight_mul_inv_le_log (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 p, (1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (k : ℝ)) ≤
      Real.log ((p : ℝ) + 1) := by
  have hid : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (1 - (k : ℝ) / ((n : ℝ) + 1)) * (1 / (k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hsum_const :
          ∑ _k ∈ Finset.Icc 1 n, (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) =
            (n : ℝ) * (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
        simp [mul_sub]
      have hdiff : ∑ k ∈ Finset.Icc 1 n,
            (1 - (k : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) * (1 / (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, (1 - (k : ℝ) / ((n : ℝ) + 1)) * (1 / (k : ℝ)) +
            (n : ℝ) * (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
        rw [← hsum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
        field_simp [hk_ne]; push_cast; ring
      rw [hdiff, ih]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hn1, hn2]; ring
  rw [hid p]
  induction p with
  | zero => simp
  | succ p ih =>
    have hIcc : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : p + 1 ∉ Finset.Icc 1 p := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hp2_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : 1 / (((p + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (((p + 1 : ℕ) : ℝ) + 1) - Real.log ((p : ℝ) + 1) := by
      have hlog_le := Real.log_le_sub_one_of_pos (by positivity :
        0 < ((p : ℝ) + 1) / (((p + 1 : ℕ) : ℝ) + 1))
      rw [Real.log_div hp1_pos.ne' hp2_pos.ne'] at hlog_le
      have halg : ((p : ℝ) + 1) / (((p + 1 : ℕ) : ℝ) + 1) - 1 =
          -(1 / (((p + 1 : ℕ) : ℝ) + 1)) := by
        push_cast; field_simp [hp2_pos.ne']; ring
      linarith
    linarith

/-- Explicit logarithmic off-peak upper bound for `PaperLib.Fourier.ditheredTrigFejerKernel`
with the uniform dithering window `PaperLib.Fourier.uniformDitherWindow Γ`: for `0 < Γ` and
`0 < g ≤ |ΔE|`,
`ditheredTrigFejerKernel p (uniformDitherWindow Γ) γ ΔE ≤ 1 + 2 * Real.log ((p : ℝ) + 1) / (Γ * g)`.
-/
theorem ditheredTrigFejerKernel_uniformWindow_le (p : ℕ) {Γ g ΔE : ℝ}
    (hΓ : 0 < Γ) (hg : 0 < g) (hΔE : g ≤ |ΔE|) (γ : ℝ) :
    ditheredTrigFejerKernel p (uniformDitherWindow Γ) γ ΔE ≤
      1 + 2 * Real.log ((p : ℝ) + 1) / (Γ * g) := by
  have hbound := ditheredTrigFejerKernel_le_fourier_bound p (integrable_uniformDitherWindow Γ)
    (integral_uniformDitherWindow hΓ) γ ΔE
  have hΔE_ne : ΔE ≠ 0 := abs_pos.mp (hg.trans_le hΔE)
  have hsum : ∑ k ∈ Finset.Icc 1 p,
      (1 - (k : ℝ) / ((p : ℝ) + 1)) *
        ‖∫ u : ℝ,
          (uniformDitherWindow Γ u : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖ ≤
      Real.log ((p : ℝ) + 1) / (Γ * g) := by
    have hterm : ∀ k ∈ Finset.Icc 1 p,
        (1 - (k : ℝ) / ((p : ℝ) + 1)) *
          ‖∫ u : ℝ,
            (uniformDitherWindow Γ u : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖ ≤
          (1 / (Γ * g)) * ((1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (k : ℝ))) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
      have hcoef : 0 ≤ 1 - (k : ℝ) / ((p : ℝ) + 1) :=
        sub_nonneg.mpr ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.le_succ_of_le hk.2))
      have hcongr : (∫ u : ℝ,
          (uniformDitherWindow Γ u : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))) =
          ∫ u : ℝ,
            (uniformDitherWindow Γ u : ℂ) *
              Complex.exp (Complex.I * (((k : ℝ) * ΔE : ℝ) : ℂ) * (u : ℂ)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by push_cast; ring_nf)
      have hle_g : 1 / (Γ * |(k : ℝ) * ΔE|) ≤ (1 / (Γ * g)) * (1 / (k : ℝ)) := by
        rw [abs_mul, abs_of_pos hk_pos]
        have h1 : 1 / (Γ * ((k : ℝ) * |ΔE|)) ≤ 1 / (Γ * ((k : ℝ) * g)) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact h1.trans_eq (by field_simp [hΓ.ne', hg.ne', hk_pos.ne'])
      rw [hcongr]
      calc (1 - (k : ℝ) / ((p : ℝ) + 1)) *
            ‖∫ u : ℝ,
              (uniformDitherWindow Γ u : ℂ) *
                Complex.exp (Complex.I * (((k : ℝ) * ΔE : ℝ) : ℂ) * (u : ℂ))‖
          ≤ (1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (Γ * |(k : ℝ) * ΔE|)) :=
            mul_le_mul_of_nonneg_left
              (norm_fourier_uniformDitherWindow_le hΓ (mul_ne_zero hk_pos.ne' hΔE_ne)) hcoef
        _ ≤ (1 - (k : ℝ) / ((p : ℝ) + 1)) * ((1 / (Γ * g)) * (1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hle_g hcoef
        _ = (1 / (Γ * g)) * ((1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (k : ℝ))) := by ring
    calc ∑ k ∈ Finset.Icc 1 p,
          (1 - (k : ℝ) / ((p : ℝ) + 1)) *
            ‖∫ u : ℝ,
              (uniformDitherWindow Γ u : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (ΔE : ℂ) * (u : ℂ))‖
        ≤ ∑ k ∈ Finset.Icc 1 p,
            (1 / (Γ * g)) * ((1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (1 / (Γ * g)) *
            ∑ k ∈ Finset.Icc 1 p, (1 - (k : ℝ) / ((p : ℝ) + 1)) * (1 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (Γ * g)) * Real.log ((p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_fejer_weight_mul_inv_le_log p) (by positivity)
      _ = Real.log ((p : ℝ) + 1) / (Γ * g) := by ring
  calc ditheredTrigFejerKernel p (uniformDitherWindow Γ) γ ΔE
      ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 p, _ := hbound
    _ ≤ 1 + 2 * (Real.log ((p : ℝ) + 1) / (Γ * g)) := by gcongr
    _ = 1 + 2 * Real.log ((p : ℝ) + 1) / (Γ * g) := by ring

end UniformDitheringWindow

section DitheredRatio

private lemma integral_mul_div_ge_of_supporting_line {w N D : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (hND_intble : Integrable fun u ↦ w u * (N u / D u))
    (hD_intble : Integrable fun u ↦ w u * D u)
    {N_min : ℝ} (hN_min_pos : 0 < N_min)
    (hN_ge : ∀ u, w u ≠ 0 → N_min ≤ N u)
    (hD_ge : ∀ u, w u ≠ 0 → N u ≤ D u) :
    N_min / (∫ u : ℝ, w u * D u) ≤ ∫ u : ℝ, w u * (N u / D u) := by
  set t₀ : ℝ := ∫ u : ℝ, w u * D u
  have ht₀_ge : N_min ≤ t₀ := by
    have hle : ∫ u : ℝ, w u * N_min ≤ ∫ u : ℝ, w u * D u :=
      MeasureTheory.integral_mono (hw_intble.mul_const N_min) hD_intble fun u ↦ by
        by_cases hwu : w u = 0
        · simp [hwu]
        · exact mul_le_mul_of_nonneg_left ((hN_ge u hwu).trans (hD_ge u hwu)) (hw_nonneg u)
    rwa [MeasureTheory.integral_mul_const, hw_int, one_mul] at hle
  have ht₀_pos : 0 < t₀ := hN_min_pos.trans_le ht₀_ge
  have hpt : ∀ u : ℝ,
      (2 * N_min / t₀) * w u - (N_min / t₀ ^ 2) * (w u * D u) ≤ w u * (N u / D u) := by
    intro u
    by_cases hwu : w u = 0
    · simp [hwu]
    · have hwu_pos : 0 < w u := lt_of_le_of_ne (hw_nonneg u) (Ne.symm hwu)
      have hNu : N_min ≤ N u := hN_ge u hwu
      have hDu_pos : 0 < D u := hN_min_pos.trans_le (hNu.trans (hD_ge u hwu))
      have hsupp : 2 * N_min / t₀ - (N_min / t₀ ^ 2) * D u ≤ N_min / D u := by
        rw [← sub_nonneg, show N_min / D u - (2 * N_min / t₀ - (N_min / t₀ ^ 2) * D u) =
            N_min * (D u - t₀) ^ 2 / (D u * t₀ ^ 2) by field_simp [hDu_pos.ne', ht₀_pos.ne']; ring]
        positivity
      have hcomb : 2 * N_min / t₀ - (N_min / t₀ ^ 2) * D u ≤ N u / D u :=
        hsupp.trans (div_le_div_of_nonneg_right hNu hDu_pos.le)
      calc (2 * N_min / t₀) * w u - (N_min / t₀ ^ 2) * (w u * D u)
          = w u * (2 * N_min / t₀ - (N_min / t₀ ^ 2) * D u) := by ring
        _ ≤ w u * (N u / D u) := mul_le_mul_of_nonneg_left hcomb hwu_pos.le
  have hint_le := MeasureTheory.integral_mono
    ((hw_intble.const_mul _).sub (hD_intble.const_mul _)) hND_intble hpt
  have hint_eval : ∫ u : ℝ, ((2 * N_min / t₀) * w u - (N_min / t₀ ^ 2) * (w u * D u)) =
      N_min / t₀ := by
    rw [MeasureTheory.integral_sub (hw_intble.const_mul _) (hD_intble.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_int]
    change (2 * N_min / t₀) * 1 - (N_min / t₀ ^ 2) * t₀ = N_min / t₀
    field_simp [ht₀_pos.ne']; ring
  exact hint_eval ▸ hint_le

private lemma integrable_weighted_fejer_sum (p : ℕ) {w : ℝ → ℝ} (hw_intble : Integrable w)
    (γ : ℝ) {ι : Type*} (s : Finset ι) (W : ι → ℝ) (E : ι → ℝ) (E₀ : ℝ) :
    Integrable fun u : ℝ ↦
      w u * ∑ y ∈ s, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀)) := by
  have hrewrite :
      (fun u : ℝ ↦ w u * ∑ y ∈ s, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))) =
      fun u : ℝ ↦ ∑ y ∈ s, (W y) * (w u * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))) := by
    ext u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrewrite]
  exact MeasureTheory.integrable_finsetSum s fun y _ ↦
    (integrable_mul_trigFejerKernel p hw_intble γ (E y - E₀)).const_mul (W y)

private lemma integrable_weighted_fejer_ratio (p : ℕ) {w : ℝ → ℝ} (hw_intble : Integrable w)
    (γ : ℝ) {ι : Type*} [Fintype ι] {W : ι → ℝ} (hW_nonneg : ∀ y, 0 ≤ W y)
    (Ω : Finset ι) (E : ι → ℝ) (E₀ : ℝ) :
    Integrable fun u : ℝ ↦
      w u *
        ((∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))) /
         (∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀)))) := by
  let N : ℝ → ℝ := fun u ↦ ∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))
  let D : ℝ → ℝ := fun u ↦ ∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))
  have hN_cont : Continuous N := continuous_finsetSum _ fun x _ ↦
    continuous_const.mul ((continuous_trigFejerKernel (p + 1)).comp (by fun_prop))
  have hD_cont : Continuous D := continuous_finsetSum _ fun y _ ↦
    continuous_const.mul ((continuous_trigFejerKernel (p + 1)).comp (by fun_prop))
  refine (hw_intble.bdd_mul (c := 1)
      (hN_cont.measurable.div hD_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)).congr
    (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  have hN_nonneg : 0 ≤ N u :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hW_nonneg x) (trigFejerKernel_nonneg (p + 1) _)
  have hD_nonneg : 0 ≤ D u :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hW_nonneg y) (trigFejerKernel_nonneg (p + 1) _)
  have hND : N u ≤ D u :=
    Finset.sum_le_univ_sum_of_nonneg fun y ↦
      mul_nonneg (hW_nonneg y) (trigFejerKernel_nonneg (p + 1) _)
  dsimp only [Pi.div_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hN_nonneg hD_nonneg)]
  exact div_le_one_of_le₀ hND hD_nonneg

private lemma integral_weighted_fejer_denominator_le (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (γ : ℝ) {ι : Type*} [Fintype ι] {W : ι → ℝ}
    (hW_nonneg : ∀ y, 0 ≤ W y) (hW_sum : ∑ y, W y = 1)
    (Ω : Finset ι) {E : ι → ℝ} {E₀ η : ℝ}
    (hΩ_out : ∀ y ∉ Ω, ditheredTrigFejerKernel p w γ (E y - E₀) ≤ η) :
    ∫ u : ℝ, w u * (∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))) ≤
      ((p : ℝ) + 1) * (∑ x ∈ Ω, W x) + η * (1 - ∑ x ∈ Ω, W x) := by
  classical
  have hrewrite :
      (fun u : ℝ ↦ w u * ∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))) =
      fun u : ℝ ↦ ∑ y, (W y) * (w u * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))) := by
    ext u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrewrite, MeasureTheory.integral_finsetSum _ fun y _ ↦
    (integrable_mul_trigFejerKernel p hw_intble γ (E y - E₀)).const_mul (W y)]
  simp_rw [MeasureTheory.integral_const_mul, ← ditheredTrigFejerKernel_def]
  have hsplit : ∑ y, W y * ditheredTrigFejerKernel p w γ (E y - E₀) =
      (∑ x ∈ Ω, W x * ditheredTrigFejerKernel p w γ (E x - E₀)) +
        (∑ y ∈ Finset.univ \ Ω, W y * ditheredTrigFejerKernel p w γ (E y - E₀)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Ω), add_comm]
  have hin : ∑ x ∈ Ω, W x * ditheredTrigFejerKernel p w γ (E x - E₀) ≤
      ((p : ℝ) + 1) * (∑ x ∈ Ω, W x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_comm ((p : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left
      (ditheredTrigFejerKernel_le p hw_intble hw_nonneg hw_int γ (E x - E₀)) (hW_nonneg x)
  have hout : ∑ y ∈ Finset.univ \ Ω, W y * ditheredTrigFejerKernel p w γ (E y - E₀) ≤
      η * (1 - ∑ x ∈ Ω, W x) := by
    have hcomp : ∑ y ∈ Finset.univ \ Ω, W y = 1 - ∑ x ∈ Ω, W x := by
      have hs := Finset.sum_sdiff (f := W) (Finset.subset_univ Ω)
      linarith
    rw [← hcomp, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [mul_comm (W y)]
    exact mul_le_mul_of_nonneg_right (hΩ_out y (Finset.mem_sdiff.mp hy).2) (hW_nonneg y)
  linarith

private lemma integral_weighted_fejer_denominator_pos {w N D : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (hD_intble : Integrable fun u ↦ w u * D u)
    {N_min : ℝ} (hN_min_pos : 0 < N_min)
    (hN_ge : ∀ u, w u ≠ 0 → N_min ≤ N u)
    (hD_ge : ∀ u, w u ≠ 0 → N u ≤ D u) :
    0 < ∫ u : ℝ, w u * D u := by
  have hle : ∫ u : ℝ, w u * N_min ≤ ∫ u : ℝ, w u * D u :=
    MeasureTheory.integral_mono (hw_intble.mul_const N_min) hD_intble fun u ↦ by
      by_cases hwu : w u = 0
      · simp [hwu]
      · exact mul_le_mul_of_nonneg_left ((hN_ge u hwu).trans (hD_ge u hwu)) (hw_nonneg u)
  rw [MeasureTheory.integral_mul_const, hw_int, one_mul] at hle
  exact hN_min_pos.trans_le hle

/-- Supporting-line convexity / Jensen ratio inequality for dithered weighted Fejér ensembles:
when `E x = E₀` on `Ω` and `ditheredTrigFejerKernel p w γ (E y - E₀) ≤ η` outside `Ω`, the
`w`-averaged signal-to-total Fejér ratio is at least
`((p + 1) * C) / ((p + 1) * C + η * (1 - C))` where `C = ∑ x ∈ Ω, W x`. -/
theorem ditheredWeightedFejer_ratio_ge (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (γ : ℝ) {ι : Type*} [Fintype ι] {W : ι → ℝ}
    (hW_nonneg : ∀ y, 0 ≤ W y) (hW_sum : ∑ y, W y = 1)
    (Ω : Finset ι) (hC : 0 < ∑ x ∈ Ω, W x) {E : ι → ℝ} {E₀ η : ℝ}
    (hΩ_in : ∀ x ∈ Ω, E x = E₀)
    (hΩ_out : ∀ y ∉ Ω, ditheredTrigFejerKernel p w γ (E y - E₀) ≤ η) :
    ((p : ℝ) + 1) * (∑ x ∈ Ω, W x) /
      (((p : ℝ) + 1) * (∑ x ∈ Ω, W x) + η * (1 - ∑ x ∈ Ω, W x)) ≤
      ∫ u : ℝ, w u *
        ((∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))) /
         (∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀)))) := by
  let N : ℝ → ℝ := fun u ↦ ∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))
  let D : ℝ → ℝ := fun u ↦ ∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))
  set N_min : ℝ := ((p : ℝ) + 1) * (∑ x ∈ Ω, W x)
  have hN_min_pos : 0 < N_min := by positivity
  have hN_ge : ∀ u, w u ≠ 0 → N_min ≤ N u := fun u _ ↦ le_of_eq <| by
    dsimp only [N, N_min]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [hΩ_in x hx, sub_self, mul_zero, trigFejerKernel_zero_right]
      push_cast
      ring
  have hD_ge : ∀ u, w u ≠ 0 → N u ≤ D u := fun u _ ↦
    Finset.sum_le_univ_sum_of_nonneg fun y ↦
      mul_nonneg (hW_nonneg y) (trigFejerKernel_nonneg (p + 1) _)
  have hD_int := integrable_weighted_fejer_sum p hw_intble γ Finset.univ W E E₀
  have hsupp := integral_mul_div_ge_of_supporting_line hw_intble hw_nonneg hw_int
    (integrable_weighted_fejer_ratio p hw_intble γ hW_nonneg Ω E E₀) hD_int hN_min_pos hN_ge hD_ge
  have hden_le := integral_weighted_fejer_denominator_le p hw_intble hw_nonneg hw_int γ
    hW_nonneg hW_sum Ω hΩ_out
  have hden_pos := integral_weighted_fejer_denominator_pos hw_intble hw_nonneg hw_int hD_int
    hN_min_pos hN_ge hD_ge
  exact (div_le_div_of_nonneg_left hN_min_pos.le hden_pos hden_le).trans hsupp

/-- Main-lobe variant of `PaperLib.Fourier.ditheredWeightedFejer_ratio_ge` when
`|(γ + u) * (E x - E₀)| ≤ c / (p + 1)` on `Ω` for `w u ≠ 0` and `0 < c < π`. -/
theorem ditheredWeightedFejer_ratio_ge_of_mainLobe (p : ℕ) {w : ℝ → ℝ}
    (hw_intble : Integrable w) (hw_nonneg : ∀ u, 0 ≤ w u) (hw_int : ∫ u, w u = 1)
    (γ : ℝ) {ι : Type*} [Fintype ι] {W : ι → ℝ}
    (hW_nonneg : ∀ y, 0 ≤ W y) (hW_sum : ∑ y, W y = 1)
    (Ω : Finset ι) (hC : 0 < ∑ x ∈ Ω, W x) {E : ι → ℝ} {E₀ c η : ℝ}
    (hc0 : 0 < c) (hcpi : c < Real.pi)
    (hΩ_in : ∀ u, w u ≠ 0 → ∀ x ∈ Ω, |(γ + u) * (E x - E₀)| ≤ c / ((p : ℝ) + 1))
    (hΩ_out : ∀ y ∉ Ω, ditheredTrigFejerKernel p w γ (E y - E₀) ≤ η) :
    (Real.sin (c / 2) / (c / 2)) ^ 2 * ((p : ℝ) + 1) * (∑ x ∈ Ω, W x) /
      (((p : ℝ) + 1) * (∑ x ∈ Ω, W x) + η * (1 - ∑ x ∈ Ω, W x)) ≤
      ∫ u : ℝ, w u *
        ((∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))) /
         (∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀)))) := by
  let N : ℝ → ℝ := fun u ↦ ∑ x ∈ Ω, W x * trigFejerKernel (p + 1) ((γ + u) * (E x - E₀))
  let D : ℝ → ℝ := fun u ↦ ∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀))
  set α : ℝ := (Real.sin (c / 2) / (c / 2)) ^ 2
  set N_min : ℝ := α * ((p : ℝ) + 1) * (∑ x ∈ Ω, W x)
  have hα_pos : 0 < α := sin_div_half_sq_pos hc0 hcpi
  have hN_min_pos : 0 < N_min := by positivity
  have hN_ge : ∀ u, w u ≠ 0 → N_min ≤ N u := by
    intro u hwu
    dsimp only [N, N_min, α]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [mul_comm (W x)]
    have hml := trigFejerKernel_mainLobe_ge (N := p + 1) (Nat.succ_pos p) hc0 hcpi
      ((hΩ_in u hwu x hx).trans_eq (by push_cast; rfl))
    have hml' : (Real.sin (c / 2) / (c / 2)) ^ 2 * ((p : ℝ) + 1) ≤
        trigFejerKernel (p + 1) ((γ + u) * (E x - E₀)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hml
    exact mul_le_mul_of_nonneg_right hml' (hW_nonneg x)
  have hD_ge : ∀ u, w u ≠ 0 → N u ≤ D u := fun u _ ↦
    Finset.sum_le_univ_sum_of_nonneg fun y ↦
      mul_nonneg (hW_nonneg y) (trigFejerKernel_nonneg (p + 1) _)
  have hD_int := integrable_weighted_fejer_sum p hw_intble γ Finset.univ W E E₀
  have hsupp := integral_mul_div_ge_of_supporting_line hw_intble hw_nonneg hw_int
    (integrable_weighted_fejer_ratio p hw_intble γ hW_nonneg Ω E E₀) hD_int hN_min_pos hN_ge hD_ge
  have hden_le := integral_weighted_fejer_denominator_le p hw_intble hw_nonneg hw_int γ
    hW_nonneg hW_sum Ω hΩ_out
  have hden_pos := integral_weighted_fejer_denominator_pos hw_intble hw_nonneg hw_int hD_int
    hN_min_pos hN_ge hD_ge
  exact (div_le_div_of_nonneg_left hN_min_pos.le hden_pos hden_le).trans hsupp

/-- Uniform-window specialization of `PaperLib.Fourier.ditheredWeightedFejer_ratio_ge`: for
`w = uniformDitherWindow Γ` (`0 < Γ`), `E x = E₀` on `Ω`, and `g ≤ |E y - E₀|` (`0 < g`) outside
`Ω`, letting `C = ∑ x ∈ Ω, W x` and `x = ((p + 1) * C) / (1 + 2 * log (p + 1) / (Γ * g))`, the
dithered weighted Fejér ratio is at least `x / ((1 - C) + x)`. -/
theorem ditheredWeightedFejer_ratio_ge_uniformWindow (p : ℕ) {Γ g : ℝ}
    (hΓ : 0 < Γ) (hg : 0 < g) (γ : ℝ) {ι : Type*} [Fintype ι] {W : ι → ℝ}
    (hW_nonneg : ∀ y, 0 ≤ W y) (hW_sum : ∑ y, W y = 1)
    (Ω : Finset ι) (hC : 0 < ∑ x ∈ Ω, W x) {E : ι → ℝ} {E₀ : ℝ}
    (hΩ_in : ∀ x ∈ Ω, E x = E₀)
    (hΩ_out : ∀ y ∉ Ω, g ≤ |E y - E₀|) :
    let C := ∑ x ∈ Ω, W x
    let η := 1 + 2 * Real.log ((p : ℝ) + 1) / (Γ * g)
    let x := ((p : ℝ) + 1) * C / η
    x / ((1 - C) + x) ≤
      ∫ u : ℝ, uniformDitherWindow Γ u *
        ((∑ z ∈ Ω, W z * trigFejerKernel (p + 1) ((γ + u) * (E z - E₀))) /
         (∑ y, W y * trigFejerKernel (p + 1) ((γ + u) * (E y - E₀)))) := by
  intro C η x
  have hlog_nn : 0 ≤ Real.log ((p : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hratio := ditheredWeightedFejer_ratio_ge p (integrable_uniformDitherWindow Γ)
    (uniformDitherWindow_nonneg hΓ.le) (integral_uniformDitherWindow hΓ) γ
    hW_nonneg hW_sum Ω hC hΩ_in
    (fun y hy ↦ ditheredTrigFejerKernel_uniformWindow_le p hΓ hg (hΩ_out y hy) γ)
  have heq : x / ((1 - C) + x) = ((p : ℝ) + 1) * C / (((p : ℝ) + 1) * C + η * (1 - C)) := by
    dsimp only [x]; field_simp [hη_pos.ne']; ring
  exact heq.le.trans hratio

end DitheredRatio

end PaperLib.Fourier
