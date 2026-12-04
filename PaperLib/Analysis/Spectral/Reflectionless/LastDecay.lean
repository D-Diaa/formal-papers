module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Fourier Decay, Poisson Plancherel Identity, and Last's Theorem

Fourier transform and Poisson smoothing of finite Borel measures on `ℝ`, full- and half-line
Plancherel identities (including the Cauchy-norm form via vanishing of the squared Cauchy
integral), pointwise Fourier decay from `L¹` Poisson smoothing error, and Last's theorem
deducing uniform Hölder continuity from time-averaged squared Fourier decay.

## Main declarations

* `Reflectionless.measureFourier`, `Reflectionless.poissonKernel`, `Reflectionless.poissonSmooth`
* `Reflectionless.fourier_poissonKernel`, `Reflectionless.fourier_poissonSmooth`
* `Reflectionless.integral_exp_mul_norm_sq_measureFourier`,
  `Reflectionless.integral_Ioi_exp_mul_norm_sq_measureFourier`
* `Reflectionless.integral_sq_cauchy_eq_zero`,
  `Reflectionless.integral_Ioi_exp_mul_norm_sq_measureFourier_eq_cauchy`
* `Reflectionless.holder_of_avg_fourier_decay_half`, `Reflectionless.holder_of_avg_fourier_decay`
* `Reflectionless.norm_measureFourier_le_of_poissonSmooth_l1`,
  `Reflectionless.norm_measureFourier_le_of_poissonSmooth_l1_inv`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real FourierTransform

namespace Reflectionless

section MeasureFourier

/-- Fourier transform `t ↦ ∫ E, exp (-i t E) dμ(E)` of a Borel measure `μ` on `ℝ`. -/
noncomputable def measureFourier (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ

/-- Definitional formula for `Reflectionless.measureFourier`. -/
theorem measureFourier_def (μ : Measure ℝ) (t : ℝ) :
    measureFourier μ t = ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ := rfl

private theorem norm_cexp_neg_I_mul (t E : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) * (E : ℂ) = ((-(t * E) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The Fourier transform of a Borel measure is bounded in norm by its total mass. -/
theorem norm_measureFourier_le (μ : Measure ℝ) (t : ℝ) :
    ‖measureFourier μ t‖ ≤ (μ Set.univ).toReal :=
  (norm_integral_le_integral_norm _).trans_eq <| by
    rw [integral_congr_ae (.of_forall fun E ↦ norm_cexp_neg_I_mul t E)]; simp [Measure.real_def]

/-- Evaluation at `t = 0`: `measureFourier μ 0 = μ(ℝ)`. -/
@[simp, grind =]
theorem measureFourier_zero (μ : Measure ℝ) :
    measureFourier μ 0 = ((μ Set.univ).toReal : ℂ) := by
  simp [measureFourier_def, Measure.real_def]

/-- Reflection symmetry: `measureFourier μ (-t) = conj (measureFourier μ t)`. -/
theorem measureFourier_neg (μ : Measure ℝ) (t : ℝ) :
    measureFourier μ (-t) = starRingEnd ℂ (measureFourier μ t) := by
  rw [measureFourier_def, measureFourier_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun E ↦ ?_)
  dsimp only; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring

/-- The modulus of the Fourier transform of a Borel measure is an even function of `t`. -/
@[simp, grind =]
theorem norm_measureFourier_neg (μ : Measure ℝ) (t : ℝ) :
    ‖measureFourier μ (-t)‖ = ‖measureFourier μ t‖ := by
  rw [measureFourier_neg, Complex.norm_conj]

/-- The Fourier transform of a finite Borel measure on `ℝ` is continuous. -/
theorem continuous_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (measureFourier μ) :=
  continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (fun t ↦ (by fun_prop : Continuous fun E : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ))).aestronglyMeasurable)
    (fun t ↦ .of_forall fun E ↦ by rw [norm_cexp_neg_I_mul])
    (integrable_const 1) (.of_forall fun E ↦ by fun_prop)

/-- Bridge from a nonnegative integrable density `f` to `measureFourier` of the weighted measure. -/
theorem measureFourier_withDensity_ofReal {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x, 0 ≤ f x) (t : ℝ) :
    measureFourier (volume.withDensity fun E ↦ ENNReal.ofReal (f E)) t =
      ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) * (f E : ℂ) := by
  rw [measureFourier_def,
    TauCeti.Probability.integral_withDensity_ofReal hf.aemeasurable (.of_forall hf0)]
  exact integral_congr_ae (.of_forall fun E ↦ by dsimp only; rw [Complex.real_smul, mul_comm])

end MeasureFourier

section PoissonSmoothing

/-- The Poisson kernel `P_y(x) = π⁻¹ * (y / (x ^ 2 + y ^ 2))`. -/
noncomputable def poissonKernel (y x : ℝ) : ℝ :=
  Real.pi⁻¹ * (y / (x ^ 2 + y ^ 2))

/-- Definitional formula for `Reflectionless.poissonKernel`. -/
theorem poissonKernel_def (y x : ℝ) :
    poissonKernel y x = Real.pi⁻¹ * (y / (x ^ 2 + y ^ 2)) := rfl

/-- The Poisson smoothing `(P_y * μ)(x) = ∫ E, P_y(x - E) dμ(E)` of a Borel measure `μ` on `ℝ`. -/
noncomputable def poissonSmooth (μ : Measure ℝ) (y x : ℝ) : ℝ :=
  ∫ E : ℝ, poissonKernel y (x - E) ∂μ

/-- Definitional formula for `Reflectionless.poissonSmooth`. -/
theorem poissonSmooth_def (μ : Measure ℝ) (y x : ℝ) :
    poissonSmooth μ y x = ∫ E : ℝ, poissonKernel y (x - E) ∂μ := rfl

private theorem poissonKernel_eq_cauchyPDFReal {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poissonKernel y x = ProbabilityTheory.cauchyPDFReal 0 (NNReal.mk y hy.le) x := by
  rw [poissonKernel_def, ProbabilityTheory.cauchyPDFReal_def]
  simp only [sub_zero, NNReal.coe_mk, div_eq_mul_inv, mul_assoc]

private theorem poissonKernel_nonneg {y : ℝ} (hy : 0 ≤ y) (x : ℝ) : 0 ≤ poissonKernel y x := by
  rw [poissonKernel_def]; positivity

private theorem poissonKernel_le_inv_pi_mul_y {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poissonKernel y x ≤ (Real.pi * y)⁻¹ := by
  rw [poissonKernel_def, show (Real.pi * y)⁻¹ = Real.pi⁻¹ * (y / y ^ 2) by
    field_simp [Real.pi_ne_zero, hy.ne']]
  gcongr; exact le_add_of_nonneg_left (sq_nonneg x)

private theorem continuous_poissonKernel {y : ℝ} (hy : 0 < y) : Continuous (poissonKernel y) :=
  continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)

private theorem integrable_poissonKernel {y : ℝ} (hy : 0 < y) : Integrable (poissonKernel y) := by
  simpa only [funext (poissonKernel_eq_cauchyPDFReal hy)] using
    ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := NNReal.mk y hy.le)

private theorem integral_poissonKernel {y : ℝ} (hy : 0 < y) : ∫ x : ℝ, poissonKernel y x = 1 := by
  rw [show poissonKernel y = ProbabilityTheory.cauchyPDFReal 0 (NNReal.mk y hy.le) from
    funext (poissonKernel_eq_cauchyPDFReal hy)]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (NNReal.coe_ne_zero.mp hy.ne')

private theorem inv_sq_add_sq_shift_eq {y : ℝ} (hy : 0 < y) (E x : ℝ) :
    ((x - E) ^ 2 + y ^ 2)⁻¹ = (Real.pi / y) * poissonKernel y (x - E) := by
  rw [poissonKernel_def]; field_simp [Real.pi_ne_zero, hy.ne']

private theorem integrable_inv_sq_add_sq_shift {y : ℝ} (hy : 0 < y) (E : ℝ) :
    Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + y ^ 2)⁻¹) volume := by
  simpa only [inv_sq_add_sq_shift_eq hy E] using
    ((integrable_poissonKernel hy).comp_sub_right E).const_mul (Real.pi / y)

private theorem integral_inv_sq_add_sq_shift {y : ℝ} (hy : 0 < y) (E : ℝ) :
    ∫ x : ℝ, ((x - E) ^ 2 + y ^ 2)⁻¹ = Real.pi / y := by
  simp only [inv_sq_add_sq_shift_eq hy E, integral_const_mul,
    integral_sub_right_eq_self (poissonKernel y) E, integral_poissonKernel hy, mul_one]

private theorem norm_poissonKernel_le {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖poissonKernel y x‖ ≤ (Real.pi * y)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hy.le _)]
  exact poissonKernel_le_inv_pi_mul_y hy _

private theorem integrable_poissonKernel_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) (x : ℝ) : Integrable (fun E : ℝ ↦ poissonKernel y (x - E)) μ :=
  (integrable_const ((Real.pi * y)⁻¹)).mono'
    ((continuous_poissonKernel hy).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_poissonKernel_le hy _)

/-- The Poisson smoothing of any Borel measure is nonnegative for `y ≥ 0`. -/
theorem poissonSmooth_nonneg (μ : Measure ℝ) {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    0 ≤ poissonSmooth μ y x := integral_nonneg fun E ↦ poissonKernel_nonneg hy (x - E)

/-- Pointwise upper bound on the Poisson smoothing of a finite Borel measure. -/
theorem poissonSmooth_le (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poissonSmooth μ y x ≤ (Real.pi * y)⁻¹ * (μ Set.univ).toReal :=
  (integral_mono (integrable_poissonKernel_sub μ hy x) (integrable_const _)
    fun _ ↦ poissonKernel_le_inv_pi_mul_y hy _).trans_eq <| by simp [Measure.real_def, mul_comm]

/-- The Poisson smoothing of a finite Borel measure is continuous for `0 < y`. -/
theorem continuous_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    Continuous (poissonSmooth μ y) :=
  continuous_of_dominated (bound := fun _ : ℝ ↦ (Real.pi * y)⁻¹)
    (fun _ ↦ ((continuous_poissonKernel hy).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ norm_poissonKernel_le hy _) (integrable_const _)
    (.of_forall fun _ ↦ (continuous_poissonKernel hy).comp (continuous_id.sub continuous_const))

/-- The Poisson smoothing of a finite Borel measure is Borel measurable for `0 < y`. -/
theorem measurable_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    Measurable (poissonSmooth μ y) := (continuous_poissonSmooth μ hy).measurable

private theorem integrable_poissonKernel_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    Integrable (Function.uncurry fun x E : ℝ ↦ poissonKernel y (x - E)) (volume.prod μ) := by
  have hcont : Continuous (Function.uncurry fun x E : ℝ ↦ poissonKernel y (x - E)) :=
    (continuous_poissonKernel hy).comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨.of_forall fun E ↦ (integrable_poissonKernel hy).comp_sub_right E, ?_⟩
  change Integrable (fun E : ℝ ↦ ∫ x : ℝ, ‖poissonKernel y (x - E)‖) μ
  rw [show (fun E : ℝ ↦ ∫ x : ℝ, ‖poissonKernel y (x - E)‖) = fun _ ↦ (1 : ℝ) by
    ext E; rw [integral_congr_ae (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hy.le _)]),
      integral_sub_right_eq_self (poissonKernel y) E, integral_poissonKernel hy]]
  exact integrable_const 1

/-- The Poisson smoothing of a finite Borel measure is Lebesgue integrable for `0 < y`. -/
theorem integrable_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    Integrable (poissonSmooth μ y) volume := (integrable_poissonKernel_prod μ hy).integral_prod_left

/-- Conservation of total mass under Poisson smoothing: `∫_ℝ (P_y * μ)(x) dx = μ(ℝ)`. -/
theorem integral_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, poissonSmooth μ y x = (μ Set.univ).toReal := by
  rw [show (∫ x : ℝ, poissonSmooth μ y x) = ∫ E : ℝ, (∫ x : ℝ, poissonKernel y (x - E)) ∂μ from
      integral_integral_swap (integrable_poissonKernel_prod μ hy)]
  simp [integral_sub_right_eq_self, integral_poissonKernel hy, Measure.real_def]

/-- The Poisson smoothing of a finite Borel measure lies in `L²(ℝ)` for `0 < y`. -/
theorem memLp_two_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    MemLp (poissonSmooth μ y) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_poissonSmooth μ hy).aestronglyMeasurable]
  refine ((integrable_poissonSmooth μ hy).const_mul ((Real.pi * y)⁻¹ * (μ Set.univ).toReal)).mono'
    ((continuous_poissonSmooth μ hy).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (poissonSmooth_le μ hy x) (poissonSmooth_nonneg μ hy.le x)

/-- Fourier transform of the Poisson kernel: `∫_ℝ e^{-i t x} P_y(x) dx = e^{-y |t|}` (`0 < y`). -/
theorem fourier_poissonKernel {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonKernel y x : ℂ) =
      (Real.exp (-y * |t|) : ℂ) := by
  let γ : ℝ≥0 := NNReal.mk y hy.le
  have h := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc
    (γ := γ) (NNReal.coe_ne_zero.mp hy.ne') (-t)
  rw [abs_neg, show (γ : ℝ) = y from rfl, show -(y * |t|) = -y * |t| by ring] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [poissonKernel_eq_cauchyPDFReal hy x]; congr 2; push_cast; ring

/-- Fourier transform of Poisson smoothing:
`∫_ℝ e^{-i t x} (P_y * μ)(x) dx = e^{-y |t|} * measureFourier μ t`. -/
theorem fourier_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonSmooth μ y x : ℂ) =
      (Real.exp (-y * |t|) : ℂ) * measureFourier μ t := by
  have hprod : Integrable (Function.uncurry fun x E : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonKernel y (x - E) : ℂ))
      (volume.prod μ) :=
    (integrable_poissonKernel_prod μ hy).mono'
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (p.1 : ℂ))).mul
        (Complex.continuous_ofReal.comp ((continuous_poissonKernel hy).comp
          (continuous_fst.sub continuous_snd)))).aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, norm_mul,
          norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (poissonKernel_nonneg hy.le _)])
  have hL : ∀ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonSmooth μ y x : ℂ) =
      ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        (poissonKernel y (x - E) : ℂ) ∂μ := fun x ↦ by
    have hof := (Complex.ofRealCLM.integral_comp_comm (integrable_poissonKernel_sub μ hy x)).symm
    simp only [Complex.ofRealCLM_apply] at hof; rw [poissonSmooth_def, hof, ← integral_const_mul]
  rw [integral_congr_ae (.of_forall hL), integral_integral_swap hprod,
    integral_congr_ae (.of_forall fun E ↦ show
      (∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonKernel y (x - E) : ℂ)) =
        (Real.exp (-y * |t|) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) by
      let g : ℝ → ℂ := fun u ↦
        Complex.exp (-Complex.I * (t : ℂ) * ((u + E : ℝ) : ℂ)) * (poissonKernel y u : ℂ)
      rw [show (fun x : ℝ ↦
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (poissonKernel y (x - E) : ℂ)) =
          fun x : ℝ ↦ g (x - E) by ext x; simp [g],
        integral_sub_right_eq_self g E,
        integral_congr_ae (.of_forall fun u ↦ show g u =
          Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) *
            (Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * (poissonKernel y u : ℂ)) by
          dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring),
        integral_const_mul, fourier_poissonKernel hy t, mul_comm]),
    integral_const_mul, measureFourier_def]

/-- **Plancherel identity for Poisson smoothing**: for every finite Borel measure `μ` on `ℝ` and
`0 < y`, `∫_ℝ e^{-2 y |t|} ‖measureFourier μ t‖² dt = 2 π ∫_ℝ (poissonSmooth μ y x)² dx`. -/
theorem integral_exp_mul_norm_sq_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, Real.exp (-2 * y * |t|) * ‖measureFourier μ t‖ ^ 2 =
      2 * Real.pi * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 := by
  let f : ℝ → ℂ := fun x ↦ (poissonSmooth μ y x : ℂ)
  have hf_int : Integrable f volume := (integrable_poissonSmooth μ hy).ofReal
  have hf_mem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable,
      show (fun x : ℝ ↦ ‖f x‖ ^ 2) = fun x : ℝ ↦ (poissonSmooth μ y x) ^ 2 by ext x; simp [f]]
    exact (memLp_two_poissonSmooth μ hy).integrable_sq
  have hFf_mem : MemLp (𝓕 f) 2 volume := hf_int.memLp_fourier_two hf_mem
  have hnorm_eq : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [← hFf_mem.norm_toLp_sq, ← hf_mem.norm_toLp_sq, Lp.norm_toLp, Lp.norm_toLp,
      hf_int.eLpNorm_fourier_two_eq hf_mem]
  have hnorm_sq : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 =
      Real.exp (-2 * y * |2 * Real.pi * ξ|) * ‖measureFourier μ (2 * Real.pi * ξ)‖ ^ 2 := fun ξ ↦ by
    have h := TauCeti.integral_exp_smul_eq_fourier f (2 * Real.pi * ξ)
    rw [show (2 * Real.pi)⁻¹ • (2 * Real.pi * ξ) = ξ by
      rw [smul_eq_mul]; field_simp [Real.pi_ne_zero]] at h
    have hFf : 𝓕 f ξ =
        (Real.exp (-y * |2 * Real.pi * ξ|) : ℂ) * measureFourier μ (2 * Real.pi * ξ) := by
      rw [← h, ← fourier_poissonSmooth μ hy (2 * Real.pi * ξ)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [f, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      congr 2; push_cast; ring
    rw [hFf, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hchange := Measure.integral_comp_mul_left
    (g := fun t : ℝ ↦ Real.exp (-2 * y * |t|) * ‖measureFourier μ t‖ ^ 2) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), smul_eq_mul] at hchange
  rw [integral_congr_ae (.of_forall hnorm_sq), hchange,
    integral_congr_ae (.of_forall fun x ↦ show ‖f x‖ ^ 2 = (poissonSmooth μ y x) ^ 2 by
      simp [f])] at hnorm_eq
  rw [← hnorm_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Half-line Plancherel identity for Poisson smoothing: for every finite Borel measure `μ` on
`ℝ` and `0 < y`,
`∫ t in Ioi 0, e^{-2 y t} ‖measureFourier μ t‖² dt = π ∫_ℝ (poissonSmooth μ y x)² dx`. -/
theorem integral_Ioi_exp_mul_norm_sq_measureFourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 =
      Real.pi * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-2 * y * |t|) * ‖measureFourier μ t‖ ^ 2
  have hg_int : Integrable g volume := by
    have hcont : Continuous g := by have hc := continuous_measureFourier μ; fun_prop
    refine ((TauCeti.integrable_exp_neg_mul_abs (a := 2 * y) (by positivity)).mul_const
      ((μ Set.univ).toReal ^ 2)).mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      show -2 * y * |t| = -(2 * y * |t|) by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le μ t) 2) (Real.exp_pos _).le
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hg_int.integrableOn hg_int.integrableOn
  have heven : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g t := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) g
    rw [neg_zero] at hneg; rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [g, abs_neg, norm_measureFourier_neg]
  have hpos : ∫ t in Ioi (0 : ℝ), g t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [g, abs_of_pos (mem_Ioi.mp ht)]
  have hfull : ∫ t : ℝ, g t = 2 * Real.pi * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 :=
    integral_exp_mul_norm_sq_measureFourier μ hy
  linarith

end PoissonSmoothing

section CauchyVanishing

private noncomputable abbrev cauchyKernel (y E x : ℝ) : ℂ :=
  ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹

private theorem cauchyDenom_normSq (y E x : ℝ) :
    Complex.normSq ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))) = (x - E) ^ 2 + y ^ 2 := by
  rw [Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring

private theorem norm_cauchyKernel_eq (y E x : ℝ) :
    ‖cauchyKernel y E x‖ = (Real.sqrt ((x - E) ^ 2 + y ^ 2))⁻¹ := by
  rw [cauchyKernel, norm_inv, Complex.norm_def, cauchyDenom_normSq]

private theorem norm_cauchyKernel_sq_eq (y E x : ℝ) :
    ‖cauchyKernel y E x‖ ^ 2 = ((x - E) ^ 2 + y ^ 2)⁻¹ := by
  rw [norm_cauchyKernel_eq, inv_pow, Real.sq_sqrt (by positivity)]

private theorem cauchyDenom_ne_zero {y : ℝ} (hy : 0 < y) (E x : ℝ) :
    (E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp at him; linarith

private theorem hasDerivAt_cauchyDenom (y E x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (E : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ))) (-1) x := by
  simpa using (Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * (y : ℂ))).const_sub (E : ℂ)

private theorem tendsto_cauchyKernel_zero (y E : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ ↦ |x - E|) l atTop) :
    Tendsto (fun x : ℝ ↦ cauchyKernel y E x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp hl)
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  rw [norm_cauchyKernel_eq]
  exact inv_anti₀ hx (calc |x - E| = Real.sqrt ((x - E) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private theorem cauchyKernel_pair_integral_zero {y : ℝ} (hy : 0 < y) (E E' : ℝ) :
    ∫ x : ℝ, cauchyKernel y E x * cauchyKernel y E' x = 0 := by
  have hint : Integrable (fun x : ℝ ↦ cauchyKernel y E x * cauchyKernel y E' x) volume := by
    refine ((integrable_inv_sq_add_sq_shift hy E).add
      (integrable_inv_sq_add_sq_shift hy E')).mono'
      ((((continuous_const.sub (Complex.continuous_ofReal.add continuous_const)).inv₀
        (cauchyDenom_ne_zero hy E)).mul
      ((continuous_const.sub (Complex.continuous_ofReal.add continuous_const)).inv₀
        (cauchyDenom_ne_zero hy E'))).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    change ‖cauchyKernel y E x * cauchyKernel y E' x‖ ≤
      ((x - E) ^ 2 + y ^ 2)⁻¹ + ((x - E') ^ 2 + y ^ 2)⁻¹
    rw [norm_mul]
    nlinarith [norm_cauchyKernel_sq_eq y E x, norm_cauchyKernel_sq_eq y E' x,
      sq_nonneg (‖cauchyKernel y E x‖ - ‖cauchyKernel y E' x‖)]
  have habs_top : Tendsto (fun x : ℝ ↦ |x - E|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -E)))
  have habs_bot : Tendsto (fun x : ℝ ↦ |x - E|) atBot atTop :=
    tendsto_abs_atBot_atTop.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := -E)))
  by_cases hEq : E = E'
  · subst hEq
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ cauchyKernel y E t) (cauchyKernel y E x * cauchyKernel y E x) x :=
      fun x ↦ ((hasDerivAt_cauchyDenom y E x).inv (cauchyDenom_ne_zero hy E x)).congr_deriv
        (by have hne := cauchyDenom_ne_zero hy E x; field_simp [hne])
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint
      (tendsto_cauchyKernel_zero y E habs_bot) (tendsto_cauchyKernel_zero y E habs_top)
  · have hdiff : (E' : ℂ) - (E : ℂ) ≠ 0 :=
      fun h ↦ hEq (Complex.ofReal_inj.mp (sub_eq_zero.mp h)).symm
    let w : ℝ → ℂ := fun x ↦
      ((E' : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))) / ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))
    have hw_slit : ∀ x : ℝ, w x ∈ Complex.slitPlane := fun x ↦ Or.inr <| by
      have hden_pos : 0 < (x - E) ^ 2 + y ^ 2 := by positivity
      have hw_im : (w x).im = ((E' - E) * y) / ((x - E) ^ 2 + y ^ 2) := by
        rw [show w x = _ from rfl, Complex.div_im, cauchyDenom_normSq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero, zero_add]
        field_simp [hden_pos.ne']; ring
      rw [hw_im]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hEq)) hy.ne') hden_pos.ne'
    let G : ℝ → ℂ := fun x ↦ ((E' : ℂ) - (E : ℂ))⁻¹ * Complex.log (w x)
    have hderiv : ∀ x : ℝ, HasDerivAt G (cauchyKernel y E x * cauchyKernel y E' x) x := fun x ↦ by
      have hw' : HasDerivAt w
          ((-1 * ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))) -
            ((E' : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))) * -1) /
              ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))) ^ 2) x :=
        (hasDerivAt_cauchyDenom y E' x).div (hasDerivAt_cauchyDenom y E x)
          (cauchyDenom_ne_zero hy E x)
      refine ((hw'.clog_real (hw_slit x)).const_mul ((E' : ℂ) - (E : ℂ))⁻¹).congr_deriv ?_
      have hneE := cauchyDenom_ne_zero hy E x; have hneE' := cauchyDenom_ne_zero hy E' x
      dsimp only [w, cauchyKernel]; field_simp [hdiff, hneE, hneE']; ring
    have hG_lim : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ ↦ |x - E|) l atTop →
        Tendsto G l (𝓝 0) := fun {l} hl ↦ by
      have hw_lim : Tendsto w l (𝓝 1) := by
        rw [show w = fun x : ℝ ↦ 1 + ((E' : ℂ) - (E : ℂ)) * cauchyKernel y E x by
          ext x; have hne := cauchyDenom_ne_zero hy E x; dsimp only [w, cauchyKernel]
          field_simp [hne]; ring]
        simpa using tendsto_const_nhds.add
          ((tendsto_cauchyKernel_zero y E hl).const_mul ((E' : ℂ) - (E : ℂ)))
      simpa [G, Complex.log_one] using
        ((Complex.hasDerivAt_log (Or.inl one_pos)).continuousAt.tendsto.comp
          hw_lim).const_mul ((E' : ℂ) - (E : ℂ))⁻¹
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint
      (hG_lim habs_bot) (hG_lim habs_top)

private theorem integrable_cauchyKernel_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    Integrable (Function.uncurry fun (x : ℝ) (p : ℝ × ℝ) ↦
        cauchyKernel y p.1 x * cauchyKernel y p.2 x)
      (volume.prod (μ.prod μ)) := by
  have hcont : Continuous (Function.uncurry fun (x : ℝ) (p : ℝ × ℝ) ↦
      cauchyKernel y p.1 x * cauchyKernel y p.2 x) :=
    (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).sub
      ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const)).inv₀
      fun q ↦ cauchyDenom_ne_zero hy q.2.1 q.1).mul
    (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).sub
      ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const)).inv₀
      fun q ↦ cauchyDenom_ne_zero hy q.2.2 q.1)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  have hrow : ∀ p : ℝ × ℝ, Integrable (fun x : ℝ ↦ cauchyKernel y p.1 x * cauchyKernel y p.2 x)
      volume ∧ ∫ x : ℝ, ‖cauchyKernel y p.1 x * cauchyKernel y p.2 x‖ ≤ Real.pi / y := fun p ↦ by
    have hdom1 := integrable_inv_sq_add_sq_shift hy p.1
    have hdom2 := integrable_inv_sq_add_sq_shift hy p.2
    have hdom : Integrable
        (fun x : ℝ ↦ (1 / 2 : ℝ) * (((x - p.1) ^ 2 + y ^ 2)⁻¹ + ((x - p.2) ^ 2 + y ^ 2)⁻¹))
        volume := (hdom1.add hdom2).const_mul (1 / 2 : ℝ)
    have hpt : ∀ x : ℝ, ‖cauchyKernel y p.1 x * cauchyKernel y p.2 x‖ ≤
        (1 / 2 : ℝ) * (((x - p.1) ^ 2 + y ^ 2)⁻¹ + ((x - p.2) ^ 2 + y ^ 2)⁻¹) := fun x ↦ by
      rw [norm_mul]
      nlinarith [norm_cauchyKernel_sq_eq y p.1 x, norm_cauchyKernel_sq_eq y p.2 x,
        sq_nonneg (‖cauchyKernel y p.1 x‖ - ‖cauchyKernel y p.2 x‖)]
    have hint_p : Integrable (fun x : ℝ ↦ cauchyKernel y p.1 x * cauchyKernel y p.2 x) volume :=
      hdom.mono' (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (.of_forall hpt)
    refine ⟨hint_p, (integral_mono hint_p.norm hdom hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_add hdom1 hdom2,
      integral_inv_sq_add_sq_shift hy p.1, integral_inv_sq_add_sq_shift hy p.2]; ring
  refine ⟨.of_forall fun p ↦ (hrow p).1, (integrable_const (Real.pi / y)).mono'
    hcont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hrow p).2

/-- **Vanishing of the squared Cauchy integral**: for every finite Borel measure `μ` on `ℝ` and
`0 < y`, `∫_ℝ (∫_ℝ (E - (x + i y))⁻¹ dμ(E))² dx = 0`. -/
theorem integral_sq_cauchy_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, (∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ) ^ 2 = 0 := by
  rw [integral_congr_ae (.of_forall fun x ↦ by
      rw [sq, ← integral_prod_mul (μ := μ) (ν := μ)]),
    integral_integral_swap (integrable_cauchyKernel_prod μ hy)]
  simp only [cauchyKernel_pair_integral_zero hy, integral_zero]

/-- **Cauchy-norm Plancherel identity**: for every finite Borel measure `μ` on `ℝ` and `0 < y`,
`∫ t in Ioi 0, e^{-2 y t} ‖measureFourier μ t‖² dt =
(2 π)⁻¹ ∫_ℝ ‖∫ E, (E - (x + i y))⁻¹ dμ(E)‖² dx`. -/
theorem integral_Ioi_exp_mul_norm_sq_measureFourier_eq_cauchy (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 =
      (2 * Real.pi)⁻¹ *
        ∫ x : ℝ, ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2 := by
  let F : ℝ → ℂ := fun x ↦ ∫ E : ℝ, cauchyKernel y E x ∂μ
  have hF_im : ∀ x : ℝ, (F x).im = Real.pi * poissonSmooth μ y x := fun x ↦ by
    have hint : Integrable (fun E : ℝ ↦ cauchyKernel y E x) μ :=
      (integrable_const y⁻¹).mono'
        ((Complex.continuous_ofReal.sub continuous_const).inv₀
          (fun E ↦ cauchyDenom_ne_zero hy E x)).aestronglyMeasurable
        (.of_forall fun E ↦ by
          rw [norm_cauchyKernel_eq]
          exact inv_anti₀ hy (calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
            _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
    rw [show (F x).im = ∫ E : ℝ, (cauchyKernel y E x).im ∂μ by
        simpa only [F, RCLike.im_to_complex] using (integral_im hint).symm,
      poissonSmooth_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun E ↦ ?_)
    dsimp only; rw [cauchyKernel, Complex.inv_im, cauchyDenom_normSq, poissonKernel_def]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_add, one_mul]
    have hden : 0 < (x - E) ^ 2 + y ^ 2 := by positivity
    field_simp [Real.pi_ne_zero, hden.ne']; ring
  have hF_sq_int : Integrable (fun x : ℝ ↦ (F x) ^ 2) volume :=
    (integrable_cauchyKernel_prod μ hy).integral_prod_left.congr (.of_forall fun x ↦
      (integral_prod_mul (μ := μ) (ν := μ)
        (fun E : ℝ ↦ cauchyKernel y E x) (fun E : ℝ ↦ cauchyKernel y E x)).trans (sq (F x)).symm)
  have hre_zero : ∫ x : ℝ, ((F x) ^ 2).re = 0 := by
    have h := integral_re hF_sq_int
    rwa [RCLike.re_to_complex, integral_sq_cauchy_eq_zero μ hy, Complex.zero_re] at h
  have hint_eq : 2 * Real.pi ^ 2 * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 = ∫ x : ℝ, ‖F x‖ ^ 2 := by
    rw [← integral_const_mul, integral_congr_ae (.of_forall fun x ↦ show
        2 * Real.pi ^ 2 * (poissonSmooth μ y x) ^ 2 = ‖F x‖ ^ 2 - ((F x) ^ 2).re by
        have hsq_im : (F x).im ^ 2 = Real.pi ^ 2 * (poissonSmooth μ y x) ^ 2 := by
          rw [hF_im x, mul_pow]
        have hre2 : ((F x) ^ 2).re = (F x).re * (F x).re - (F x).im * (F x).im := by
          rw [sq, Complex.mul_re]
        rw [Complex.sq_norm, Complex.normSq_apply, hre2]; nlinarith [hsq_im]),
      integral_sub (by simpa only [norm_pow] using hF_sq_int.norm)
        (by simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hF_sq_int),
      hre_zero, sub_zero]
  rw [integral_Ioi_exp_mul_norm_sq_measureFourier μ hy, ← hint_eq]; field_simp [Real.pi_ne_zero]

end CauchyVanishing

section LastTheorem

private theorem two_mul_exp_neg_one_lt_one : 2 * Real.exp (-1) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]

private theorem integral_Ioi_exp_mul_le_of_avg_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s C T₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hT₀ : 0 < T₀)
    (havg : ∀ T ≥ T₀, T⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2 ≤ C * T ^ (-s))
    {y : ℝ} (hy : 0 < y) (hy_small : y ≤ (2 * T₀)⁻¹) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 ≤
      C * 2 ^ (s - 1) / (1 - 2 * Real.exp (-1)) * y ^ (s - 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    have hcont : Continuous f := by have hc := continuous_measureFourier μ; fun_prop
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(2 * y) < 0) 0).mul_const
      ((μ Set.univ).toReal ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      show -2 * y * t = -(2 * y) * t by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le μ t) 2) (Real.exp_pos _).le
  let T : ℝ := (2 * y)⁻¹; have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT₀_le : T₀ ≤ T := by
    dsimp only [T]; rw [le_inv_comm₀ hT₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hy_small (by positivity : (0 : ℝ) ≤ 2)
    have : 2 * (2 * T₀)⁻¹ = T₀⁻¹ := by field_simp [hT₀.ne']
    linarith
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]; constructor
    · intro ht
      have hceil : 0 < ⌈t / T⌉₊ := Nat.ceil_pos.mpr (div_pos ht hT_pos)
      refine ⟨⌈t / T⌉₊ - 1, (lt_div_iff₀ hT_pos).mp (Nat.lt_ceil.mp (Nat.sub_lt hceil one_pos)), ?_⟩
      rw [show ⌈t / T⌉₊ - 1 + 1 = ⌈t / T⌉₊ by omega]
      exact (div_le_iff₀ hT_pos).mp (Nat.le_ceil _)
    · rintro ⟨n, h1, _⟩; exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT_pos.le) h1
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]; intro t hm hn
    have hle : (((m + 1 : ℕ) : ℝ) * T) ≤ (n : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hT_pos.le
    linarith [hm.2, hn.1]
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (by rwa [← hunion])
  rw [← hunion] at hsum
  have hterm : ∀ n : ℕ, ∫ t in Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T), f t ≤
        C * 2 ^ (s - 1) * y ^ (s - 1) * (2 * Real.exp (-1)) ^ n := fun n ↦ by
    let b : ℝ := ((n + 1 : ℕ) : ℝ) * T
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    have hcont_sq : Continuous fun t : ℝ ↦ ‖measureFourier μ t‖ ^ 2 :=
      (continuous_measureFourier μ).norm.pow 2
    have h1 : ∫ t in Ioc ((n : ℝ) * T) b, f t ≤
        (Real.exp (-1)) ^ n * ∫ t in Ioc ((n : ℝ) * T) b, ‖measureFourier μ t‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (hf_int.mono_set fun t ht ↦ lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT_pos.le) ht.1)
        ((hcont_sq.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
          Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc fun t ht ↦
        mul_le_mul_of_nonneg_right (by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left ht.1.le (by positivity : 0 ≤ 2 * y)
          have hsimp : 2 * y * ((n : ℝ) * T) = (n : ℝ) := by dsimp only [T]; field_simp [hy.ne']
          linarith) (sq_nonneg _)
    have h2 : ∫ t in Ioc ((n : ℝ) * T) b, ‖measureFourier μ t‖ ^ 2 ≤
        ∫ t in Ioc (0 : ℝ) b, ‖measureFourier μ t‖ ^ 2 :=
      setIntegral_mono_set
        (hcont_sq.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun t ht ↦
          ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT_pos.le) ht.1, ht.2⟩)
    have h3 : ∫ t in Ioc (0 : ℝ) b, ‖measureFourier μ t‖ ^ 2 ≤ C * b ^ (1 - s) := by
      have hav := havg b (hT₀_le.trans <| by
        simpa only [b, one_mul] using mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) hT_pos.le)
      rw [intervalIntegral.integral_of_le hb_pos.le] at hav
      have hmul := mul_le_mul_of_nonneg_left hav hb_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
      calc ∫ t in Ioc (0 : ℝ) b, ‖measureFourier μ t‖ ^ 2 ≤ b * (C * b ^ (-s)) := hmul
        _ = C * (b ^ (1 : ℝ) * b ^ (-s)) := by rw [Real.rpow_one]; ring
        _ = C * b ^ (1 - s) := by rw [← Real.rpow_add hb_pos, sub_eq_add_neg]
    have hb_pow : b ^ (1 - s) = (((n + 1 : ℕ) : ℝ)) ^ (1 - s) * (2 ^ (s - 1) * y ^ (s - 1)) := by
      dsimp only [b, T]
      rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        Real.inv_rpow hy.le, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hy.le, neg_sub]
    have hn_pow : (((n + 1 : ℕ) : ℝ)) ^ (1 - s) ≤ (2 : ℝ) ^ n :=
      (Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ)) (by exact_mod_cast Nat.succ_pos n)
        (by linarith)).trans <| by
          rw [Real.rpow_one]; exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    calc ∫ t in Ioc ((n : ℝ) * T) b, f t
        ≤ (Real.exp (-1)) ^ n * (C * b ^ (1 - s)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      _ ≤ (Real.exp (-1)) ^ n * (C * ((2 : ℝ) ^ n * (2 ^ (s - 1) * y ^ (s - 1)))) := by
          rw [hb_pow]; gcongr
      _ = C * 2 ^ (s - 1) * y ^ (s - 1) * (2 * Real.exp (-1)) ^ n := by rw [mul_pow]; ring
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) two_mul_exp_neg_one_lt_one).mul_left
    (C * 2 ^ (s - 1) * y ^ (s - 1))
  rw [show C * 2 ^ (s - 1) * y ^ (s - 1) * (1 - 2 * Real.exp (-1))⁻¹ =
      C * 2 ^ (s - 1) / (1 - 2 * Real.exp (-1)) * y ^ (s - 1) by ring] at hgeom
  exact hasSum_le hterm hsum hgeom

private theorem sq_measure_Ioo_le_integral_sq_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    ((μ (Ioo a b)).toReal) ^ 2 ≤
      4 * Real.pi ^ 2 * (b - a) * ∫ x : ℝ, (poissonSmooth μ (b - a) x) ^ 2 := by
  let y : ℝ := b - a; have hy : 0 < y := sub_pos.mpr hab
  have hlow : ∀ x ∈ Ioo a b, (2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal ≤ poissonSmooth μ y x :=
    fun x hx ↦
      calc (2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal
          = ∫ _ in Ioo a b, (2 * Real.pi * y)⁻¹ ∂μ := by simp [Measure.real_def, mul_comm]
        _ ≤ ∫ E in Ioo a b, poissonKernel y (x - E) ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
              (integrable_poissonKernel_sub μ hy x).integrableOn measurableSet_Ioo fun E hE ↦ by
              rw [poissonKernel_def, show (2 * Real.pi * y)⁻¹ = Real.pi⁻¹ * (y / (2 * y ^ 2)) by
                field_simp [Real.pi_ne_zero, hy.ne']]
              have hsq : (x - E) ^ 2 ≤ y ^ 2 := by
                simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (x - E)) hy.le).mpr
                  (abs_le.mpr ⟨by linarith [hx.1, hE.2], by linarith [hx.2, hE.1]⟩)
              gcongr; linarith
        _ ≤ poissonSmooth μ y x := setIntegral_le_integral (integrable_poissonKernel_sub μ hy x)
              (.of_forall fun _ ↦ poissonKernel_nonneg hy.le _)
  have hint_sq := (memLp_two_poissonSmooth μ hy).integrable_sq
  have h1 : y * ((2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal) ^ 2 ≤
      ∫ x in Ioo a b, (poissonSmooth μ y x) ^ 2 := by
    rw [show y * ((2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal) ^ 2 =
        ∫ _ in Ioo a b, ((2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal) ^ 2 by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal hy.le]]
    exact setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      hint_sq.integrableOn measurableSet_Ioo fun x hx ↦
        pow_le_pow_left₀ (by positivity) (hlow x hx) 2
  have hmul := mul_le_mul_of_nonneg_left
    (h1.trans (setIntegral_le_integral hint_sq (.of_forall fun _ ↦ sq_nonneg _)))
    (by positivity : 0 ≤ 4 * Real.pi ^ 2 * y)
  have hsimp : 4 * Real.pi ^ 2 * y * (y * ((2 * Real.pi * y)⁻¹ * (μ (Ioo a b)).toReal) ^ 2) =
      ((μ (Ioo a b)).toReal) ^ 2 := by field_simp [Real.pi_ne_zero, hy.ne']; ring
  linarith

/-- **Last's quantitative Hölder criterion (explicit exponent `s / 2`)**: if a finite Borel measure
`μ` on `ℝ` satisfies `T⁻¹ ∫_0^T ‖measureFourier μ t‖² dt ≤ C T^{-s}` for `T ≥ T₀` with `0 < s`,
then `μ` is uniformly `(s / 2)`-Hölder continuous on open intervals. -/
theorem holder_of_avg_fourier_decay_half (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s C T₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hT₀ : 0 < T₀)
    (havg : ∀ T ≥ T₀, T⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2 ≤ C * T ^ (-s)) :
    ∃ C' > 0, ∀ a b : ℝ, a < b → (μ (Ioo a b)).toReal ≤ C' * (b - a) ^ (s / 2) := by
  let K : ℝ := 4 * Real.pi * C * 2 ^ (s - 1) / (1 - 2 * Real.exp (-1))
  have hK_pos : 0 < K := by
    have : 0 < 1 - 2 * Real.exp (-1) := sub_pos.mpr two_mul_exp_neg_one_lt_one
    dsimp only [K]; positivity
  let C₁ : ℝ := Real.sqrt K; let C₂ : ℝ := ((μ Set.univ).toReal + 1) * (2 * T₀) ^ (s / 2)
  refine ⟨max C₁ C₂, lt_max_of_lt_left (Real.sqrt_pos.mpr hK_pos), fun a b hab ↦ ?_⟩
  let y : ℝ := b - a; have hy : 0 < y := sub_pos.mpr hab
  by_cases hsmall : y ≤ (2 * T₀)⁻¹
  · have hpl := integral_Ioi_exp_mul_norm_sq_measureFourier μ hy
    have hdecay := integral_Ioi_exp_mul_le_of_avg_decay hs hC hT₀ havg hy hsmall
    have hsq_le : ((μ (Ioo a b)).toReal) ^ 2 ≤ K * y ^ s := by
      have h2 : ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 ≤
          Real.pi⁻¹ * (C * 2 ^ (s - 1) / (1 - 2 * Real.exp (-1)) * y ^ (s - 1)) := by
        have h := mul_le_mul_of_nonneg_left (show Real.pi * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 ≤
            C * 2 ^ (s - 1) / (1 - 2 * Real.exp (-1)) * y ^ (s - 1) by linarith)
          (inv_nonneg.mpr Real.pi_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at h
      calc ((μ (Ioo a b)).toReal) ^ 2
          ≤ 4 * Real.pi ^ 2 * y * ∫ x : ℝ, (poissonSmooth μ y x) ^ 2 :=
            sq_measure_Ioo_le_integral_sq_poissonSmooth μ hab
        _ ≤ 4 * Real.pi ^ 2 * y * (Real.pi⁻¹ * (C * 2 ^ (s - 1) /
              (1 - 2 * Real.exp (-1)) * y ^ (s - 1))) := by gcongr
        _ = K * (y * y ^ (s - 1)) := by dsimp only [K]; field_simp [Real.pi_ne_zero]
        _ = K * y ^ s := by rw [← Real.rpow_one_add' hy.le (by linarith)]; ring_nf
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_mul hK_pos.le,
      show Real.sqrt (y ^ s) = y ^ (s / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le, mul_one_div]] at hsqrt
    exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hy.le _))
  · push Not at hsmall
    have hmeas := ENNReal.toReal_mono (measure_ne_top μ Set.univ)
      (measure_mono (subset_univ (Ioo a b)))
    have h1 : (1 : ℝ) ≤ (2 * T₀ * y) ^ (s / 2) := Real.one_le_rpow (by
      have := mul_le_mul_of_nonneg_left hsmall.le (by positivity : 0 ≤ 2 * T₀)
      rwa [mul_inv_cancel₀ (by positivity)] at this) (by positivity)
    exact (calc (μ (Ioo a b)).toReal ≤ ((μ Set.univ).toReal + 1) * 1 := by linarith
      _ ≤ ((μ Set.univ).toReal + 1) * (2 * T₀ * y) ^ (s / 2) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [ENNReal.toReal_nonneg (a := μ Set.univ)])
      _ = C₂ * y ^ (s / 2) := by
          rw [Real.mul_rpow (by positivity) hy.le]; dsimp only [C₂]; ring).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg hy.le _))

/-- **Last's quantitative Hölder criterion**: if a finite Borel measure `μ` on `ℝ` satisfies
time-averaged squared Fourier decay `T⁻¹ ∫_0^T ‖measureFourier μ t‖² dt ≤ C T^{-s}` for `T ≥ T₀`
with `0 < s`, then there exist `α > 0` and `C' > 0` such that
`(μ (Ioo a b)).toReal ≤ C' * (b - a) ^ α` for all `a < b`. -/
theorem holder_of_avg_fourier_decay (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s C T₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hT₀ : 0 < T₀)
    (havg : ∀ T ≥ T₀, T⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2 ≤ C * T ^ (-s)) :
    ∃ α : ℝ, 0 < α ∧ ∃ C' > 0, ∀ a b : ℝ, a < b → (μ (Ioo a b)).toReal ≤ C' * (b - a) ^ α :=
  ⟨s / 2, half_pos hs, holder_of_avg_fourier_decay_half μ hs hC hT₀ havg⟩

end LastTheorem

section PointwiseDecay

/-- **Pointwise Fourier decay from `L¹` Poisson smoothing error**: for an absolutely continuous
finite Borel measure `μ = volume.withDensity (ENNReal.ofReal ∘ w)` with nonnegative integrable
density `w`, `(1 - e^{-y |t|}) ‖measureFourier μ t‖ ≤ ∫_ℝ |w x - poissonSmooth μ y x| dx`. -/
theorem norm_measureFourier_le_of_poissonSmooth_l1 {μ : Measure ℝ} [IsFiniteMeasure μ]
    {w : ℝ → ℝ} (hw_int : Integrable w volume) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hμ : μ = volume.withDensity fun E ↦ ENNReal.ofReal (w E))
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (1 - Real.exp (-y * |t|)) * ‖measureFourier μ t‖ ≤
      ∫ x : ℝ, |w x - poissonSmooth μ y x| := by
  have hmul_int : ∀ {g : ℝ → ℝ}, Integrable g volume →
      Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ)) volume :=
    fun hg ↦ hg.norm.mono'
      (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
        hg.ofReal.aestronglyMeasurable)
      (.of_forall fun _ ↦ by rw [norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real])
  have hsub : ((1 - Real.exp (-y * |t|) : ℝ) : ℂ) * measureFourier μ t =
      ∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((w x - poissonSmooth μ y x : ℝ) : ℂ) := by
    rw [show ((1 - Real.exp (-y * |t|) : ℝ) : ℂ) * measureFourier μ t =
        measureFourier μ t - (Real.exp (-y * |t|) : ℂ) * measureFourier μ t by push_cast; ring,
      ← fourier_poissonSmooth μ hy t,
      show measureFourier μ t = ∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (w x : ℂ)
        by rw [hμ]; exact measureFourier_withDensity_ofReal hw_int hw_nonneg t,
      ← integral_sub (hmul_int hw_int) (hmul_int (integrable_poissonSmooth μ hy))]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; push_cast; ring)
  have hnonneg : 0 ≤ 1 - Real.exp (-y * |t|) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t] : -y * |t| ≤ 0)]
  calc (1 - Real.exp (-y * |t|)) * ‖measureFourier μ t‖
      = ‖∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          ((w x - poissonSmooth μ y x : ℝ) : ℂ)‖ := by
          rw [← hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ∫ x : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          ((w x - poissonSmooth μ y x : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |w x - poissonSmooth μ y x| := integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; rw [norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real,
            Real.norm_eq_abs])

/-- Specialization of `norm_measureFourier_le_of_poissonSmooth_l1` at scale `y = |t|⁻¹` for
`1 ≤ |t|`. -/
theorem norm_measureFourier_le_of_poissonSmooth_l1_inv {μ : Measure ℝ} [IsFiniteMeasure μ]
    {w : ℝ → ℝ} (hw_int : Integrable w volume) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hμ : μ = volume.withDensity fun E ↦ ENNReal.ofReal (w E))
    {t : ℝ} (ht : 1 ≤ |t|) :
    ‖measureFourier μ t‖ ≤
      (1 - Real.exp (-1))⁻¹ * ∫ x : ℝ, |w x - poissonSmooth μ |t|⁻¹ x| := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos ht
  have h := norm_measureFourier_le_of_poissonSmooth_l1 hw_int hw_nonneg hμ (inv_pos.mpr ht_pos) t
  rw [neg_mul, inv_mul_cancel₀ ht_pos.ne'] at h
  have hc_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul

end PointwiseDecay

section Witnesses

/-- Concrete witness: the Fourier transform of the Dirac mass at `0` is identically `1`. -/
@[simp, grind =]
theorem measureFourier_dirac_zero (t : ℝ) : measureFourier (Measure.dirac (0 : ℝ)) t = 1 := by
  simp [measureFourier_def]

/-- Concrete witness: the Poisson smoothing of the Dirac mass at `0` is the Poisson kernel. -/
@[simp, grind =]
theorem poissonSmooth_dirac_zero (y x : ℝ) :
    poissonSmooth (Measure.dirac (0 : ℝ)) y x = poissonKernel y x := by simp [poissonSmooth_def]

/-- Negative witness: the Dirac mass at `0` fails averaged squared Fourier decay for every
positive exponent `s > 0`. -/
theorem not_avg_fourier_decay_dirac_zero {s C T₀ : ℝ} (hs : 0 < s) :
    ¬ ∀ T ≥ T₀, T⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier (Measure.dirac (0 : ℝ)) t‖ ^ 2 ≤
        C * T ^ (-s) := by
  intro h
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((by simpa using (tendsto_rpow_neg_atTop hs).const_mul C :
      Tendsto (fun T : ℝ ↦ C * T ^ (-s)) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let T : ℝ := max (max T₀ T₁) 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ 1)
  have hbd := h T ((le_max_left T₀ T₁).trans (le_max_left _ 1))
  have hlt := hT₁ T ((le_max_right T₀ T₁).trans (le_max_left _ 1))
  simp [hT_pos.ne'] at hbd; linarith

end Witnesses

end Reflectionless
