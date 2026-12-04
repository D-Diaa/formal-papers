module

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.LogSobolev.Herbst
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolevSharpness
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Covariance–Entropy Inequalities under Logarithmic Sobolev Bounds

This module establishes Ledoux's covariance–entropy inequality for probability measures
satisfying a logarithmic Sobolev inequality `MeasureTheory.Measure.LogSobolevInequality`,
together with its abstract sub-Gaussian duality engine, Lipschitz and one-dimensional
specializations, and exact Gaussian sharpness and Rademacher failure witnesses:

1. **Sub-Gaussian covariance–entropy duality**: for any probability measure `μ`, any
   `μ`-almost-everywhere nonnegative integrable observable `h` with `h * log h` integrable, and
   any `v`-sub-Gaussian centered observable `u`, `h * u` is integrable via Fenchel–Young duality
   for `InformationTheory.klFun` and satisfies
   `|∫ x, h x * u x ∂μ| ≤ √(2 * v * (∫ x, h x ∂μ) * E_h)` whenever `μ.entropy h ≤ E_h`.
2. **Integrability and general entropy-input bounds under LSI**: if `μ.LogSobolevInequality C`
   (`0 ≤ C`) and `g : E → ℝ` is smooth with `‖fderiv ℝ g x‖ ≤ L` (or `L`-Lipschitz on a
   finite-dimensional Borel normed space), then `f ^ 2 * (g - ∫ g ∂μ)` and `f ^ 2 * g` are
   `μ`-integrable and `|cov[fun x ↦ f x ^ 2, g; μ]| ≤ L * √(2 * C * (∫ f ^ 2 ∂μ) * E_f)`
   whenever `μ.entropy (fun x ↦ f x ^ 2) ≤ E_f`.
3. **Energy-form, smooth `C^∞`, and one-dimensional bounds**: when
   `μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ ‖fderiv ℝ f x‖ ^ 2 ∂μ` (`0 ≤ C_f`), the bound
   factorizes as `√(2 * C * C_f) * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖fderiv ℝ f x‖ ^ 2 ∂μ)`, yielding
   `2 * C * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖fderiv ℝ f x‖ ^ 2 ∂μ)` directly from `μ.LogSobolevInequality C`
   for `ContDiff ℝ ∞ f`, along with 1D `g = id` specializations on `ℝ`.
4. **Gaussian non-vacuity, sharpness, and Rademacher counterexample**: on `gaussianReal 0 1`,
   `f x = x + 1` and `g = id` yield `cov[fun x ↦ (x + 1) ^ 2, id; gaussianReal 0 1] = 2 > 0`,
   while `f x = exp (a * x / 2)` attains exact equality in both the entropy-input and smooth
   gradient-energy bounds; on `InformationTheory.rademacherMeasure`, the smooth gradient-energy
   bound fails for every `C : ℝ`.

## Main declarations

* `ProbabilityTheory.HasSubgaussianMGF.integrable_mul_of_nonneg`,
  `ProbabilityTheory.HasSubgaussianMGF.abs_integral_mul_le_of_entropy_le`,
  `ProbabilityTheory.HasSubgaussianMGF.abs_covariance_le_of_entropy_le`: abstract sub-Gaussian
  covariance–entropy integrability and bounds.
* `MeasureTheory.Measure.LogSobolevInequality.integrable_sq_mul_sub_integral`,
  `MeasureTheory.Measure.LogSobolevInequality.integrable_sq_mul`,
  `MeasureTheory.Measure.LogSobolevInequality.integrable_sq_mul_sub_integral_of_lipschitz`,
  `MeasureTheory.Measure.LogSobolevInequality.integrable_sq_mul_of_lipschitz`: integrability of
  `f ^ 2 * (g - ∫ g)` and `f ^ 2 * g` under LSI.
* `MeasureTheory.Measure.LogSobolevInequality.abs_integral_sq_mul_sub_le_of_entropy_le`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le_of_entropy_le`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_integral_sq_mul_sub_le_lipschitz`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le_lipschitz`: general
  entropy-input covariance–entropy inequalities under LSI.
* `MeasureTheory.Measure.LogSobolevInequality.abs_integral_sq_mul_sub_le_of_energy`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le_of_energy`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_integral_sq_mul_sub_le`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le_of_energy_lipschitz`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_le_of_lipschitz`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_id_le_of_entropy_le`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_id_le_of_energy`,
  `MeasureTheory.Measure.LogSobolevInequality.abs_covariance_sq_id_le`: energy-form, smooth
  `C^∞`, Lipschitz, and 1D specializations.
* `MeasureTheory.Measure.covariance_add_one_sq_id_gaussianReal`,
  `MeasureTheory.Measure.covariance_exp_half_sq_id_gaussianReal`,
  `MeasureTheory.Measure.exists_gaussian_covariance_entropy_witness`,
  `MeasureTheory.Measure.exists_rademacher_covariance_gradient_counterexample`: non-vacuity,
  exact Gaussian sharpness, and Rademacher counterexample witnesses.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal

/-! ### Part 1: Sub-Gaussian covariance–entropy duality -/

namespace ProbabilityTheory

section SubgaussianDuality

private lemma abs_le_sqrt_four_mul_of_forall_pos_mul_le {I a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t * |I| ≤ b + a * t ^ 2) : |I| ≤ √(4 * a * b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hI0 : |I| = 0 := by
      by_contra hne
      have hpos : 0 < |I| := lt_of_le_of_ne (abs_nonneg I) (Ne.symm hne)
      have ht : 0 < (b + 1) / |I| := div_pos (by linarith) hpos
      have hle := h ((b + 1) / |I|) ht
      rw [div_mul_cancel₀ _ hpos.ne', zero_mul, add_zero] at hle
      linarith
    simp [hI0]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hI0 : |I| = 0 := by
        by_contra hne
        have hpos : 0 < |I| := lt_of_le_of_ne (abs_nonneg I) (Ne.symm hne)
        have ht : 0 < |I| / (2 * a) := div_pos hpos (by positivity)
        have hle := h (|I| / (2 * a)) ht
        rw [zero_add] at hle
        have hlin : |I| ^ 2 / (2 * a) ≤ |I| ^ 2 / (4 * a) := by
          calc |I| ^ 2 / (2 * a) = (|I| / (2 * a)) * |I| := by ring
            _ ≤ a * (|I| / (2 * a)) ^ 2 := hle
            _ = |I| ^ 2 / (4 * a) := by field_simp; ring
        have hpos2 : 0 < |I| ^ 2 / (4 * a) := div_pos (sq_pos_of_pos hpos) (by positivity)
        have htwo : |I| ^ 2 / (2 * a) = 2 * (|I| ^ 2 / (4 * a)) := by field_simp; ring
        linarith
      simp [hI0]
    · set t : ℝ := √(b / a)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
      have ht_sq : t ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)
      have hle := h t ht_pos
      rw [ht_sq, mul_div_cancel₀ _ ha_pos.ne'] at hle
      have hsq : (t * |I|) ^ 2 ≤ (b + b) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ht_pos.le (abs_nonneg I)) hle 2
      rw [mul_pow, ht_sq] at hsq
      have hI_sq : |I| ^ 2 ≤ 4 * a * b := by
        have hmul := mul_le_mul_of_nonneg_right hsq (div_pos ha_pos hb_pos).le
        calc |I| ^ 2 = (b / a * |I| ^ 2) * (a / b) := by field_simp
          _ ≤ (b + b) ^ 2 * (a / b) := hmul
          _ = 4 * a * b := by field_simp; ring
      exact Real.le_sqrt_of_sq_le hI_sq

private lemma covariance_eq_integral_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hY : Integrable Y μ)
    (hXY : Integrable (fun x ↦ X x * (Y x - ∫ z, Y z ∂μ)) μ) :
    cov[X, Y; μ] = ∫ x, X x * (Y x - ∫ z, Y z ∂μ) ∂μ := by
  have hY0 : Integrable (fun x ↦ Y x - ∫ z, Y z ∂μ) μ := hY.sub (integrable_const _)
  have hint : ∫ x, Y x - ∫ z, Y z ∂μ ∂μ = 0 := by
    rw [integral_sub hY (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  rw [ProbabilityTheory.covariance]
  have hfun : (fun x ↦ (X x - μ[X]) * (Y x - μ[Y])) =
      fun x ↦ X x * (Y x - μ[Y]) - μ[X] * (Y x - μ[Y]) := funext fun x ↦ by ring
  rw [hfun, integral_sub hXY (hY0.const_mul _), integral_const_mul, hint, mul_zero, sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Integrability under entropy and sub-Gaussian MGF.** If `h : Ω → ℝ` is `μ`-almost
everywhere nonnegative with `h` and `h * log h` integrable, and `u : Ω → ℝ` has `v`-sub-Gaussian
moment-generating function under `μ`, then `h * u` is `μ`-integrable. -/
theorem HasSubgaussianMGF.integrable_mul_of_nonneg {h u : Ω → ℝ} {v : ℝ≥0}
    (hu : HasSubgaussianMGF u v μ) (hh0 : 0 ≤ᵐ[μ] h) (hh : Integrable h μ)
    (hhlog : Integrable (fun x ↦ h x * Real.log (h x)) μ) :
    Integrable (fun x ↦ h x * u x) μ := by
  have hkl : Integrable (fun x ↦ klFun (h x)) μ := by
    simp_rw [klFun_apply]
    exact (hhlog.add (integrable_const 1)).sub hh
  have he1 : Integrable (fun x ↦ Real.exp (u x)) μ := by
    simpa only [one_mul] using hu.integrable_exp_mul 1
  have he2 : Integrable (fun x ↦ Real.exp (-u x)) μ := by
    simpa only [neg_one_mul] using hu.integrable_exp_mul (-1)
  refine ((hkl.add he1).add he2).mono' (hh.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [hh0] with x hx
  have hpos := TauCeti.mul_sub_exp_sub_one_le_klFun hx (u x)
  have hneg := TauCeti.mul_sub_exp_sub_one_le_klFun hx (-u x)
  have he1_pos : 0 < Real.exp (u x) := Real.exp_pos _
  have he2_pos : 0 < Real.exp (-u x) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  constructor <;> linarith

/-- **Abstract sub-Gaussian covariance–entropy inequality.** For any `μ`-almost everywhere
nonnegative integrable `h` with `h * log h` integrable and `μ.entropy h ≤ E_h`, and any
`v`-sub-Gaussian `u`, `|∫ x, h x * u x ∂μ| ≤ √(2 * v * (∫ x, h x ∂μ) * E_h)`. -/
theorem HasSubgaussianMGF.abs_integral_mul_le_of_entropy_le {h u : Ω → ℝ} {v : ℝ≥0}
    (hu : HasSubgaussianMGF u v μ) (hh0 : 0 ≤ᵐ[μ] h) (hh : Integrable h μ)
    (hhlog : Integrable (fun x ↦ h x * Real.log (h x)) μ) {E_h : ℝ} (hEnt : μ.entropy h ≤ E_h) :
    |∫ x, h x * u x ∂μ| ≤ √(2 * (v : ℝ) * (∫ x, h x ∂μ) * E_h) := by
  have hB0 : 0 ≤ ∫ x, h x ∂μ := integral_nonneg_of_ae hh0
  have hE0 : 0 ≤ E_h := (Measure.entropy_nonneg hh0 hh hhlog).trans hEnt
  have hhu : Integrable (fun x ↦ h x * u x) μ := hu.integrable_mul_of_nonneg hh0 hh hhlog
  have hstep (s : ℝ) : s * ∫ x, h x * u x ∂μ ≤ E_h + ((v : ℝ) * (∫ x, h x ∂μ) / 2) * s ^ 2 := by
    have hsu : Integrable (fun x ↦ h x * (s * u x)) μ := by
      simpa only [show (fun x ↦ h x * (s * u x)) = fun x ↦ s * (h x * u x) from
        funext fun x ↦ by ring] using hhu.const_mul s
    have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy hh0 hh hhlog hsu
      (hu.integrable_exp_mul s)
    have hcgf : Real.log (∫ x, Real.exp (s * u x) ∂μ) ≤ (v : ℝ) * s ^ 2 / 2 := by
      simpa only [cgf, mgf] using hu.cgf_le s
    have hint_eq : ∫ x, h x * (s * u x) ∂μ = s * ∫ x, h x * u x ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have hmul : (∫ x, h x ∂μ) * Real.log (∫ x, Real.exp (s * u x) ∂μ) ≤
        (∫ x, h x ∂μ) * ((v : ℝ) * s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hcgf hB0
    linarith
  have hbound : |∫ x, h x * u x ∂μ| ≤ √(4 * ((v : ℝ) * (∫ x, h x ∂μ) / 2) * E_h) := by
    refine abs_le_sqrt_four_mul_of_forall_pos_mul_le (by positivity) hE0 fun t ht ↦ ?_
    rcases le_total 0 (∫ x, h x * u x ∂μ) with hI | hI
    · rw [abs_of_nonneg hI]
      exact hstep t
    · rw [abs_of_nonpos hI]
      simpa only [neg_sq, show t * -(∫ x, h x * u x ∂μ) = (-t) * ∫ x, h x * u x ∂μ by ring]
        using hstep (-t)
  exact hbound.trans_eq (by congr 1; ring)

/-- **Abstract sub-Gaussian covariance–entropy inequality in covariance form.** If
`g - ∫ g ∂μ` has `v`-sub-Gaussian MGF under `μ`, and `h ≥ 0` a.e. has `h` and `h * log h`
integrable with `μ.entropy h ≤ E_h`, then
`|cov[h, g; μ]| ≤ √(2 * v * (∫ x, h x ∂μ) * E_h)`. -/
theorem HasSubgaussianMGF.abs_covariance_le_of_entropy_le {h g : Ω → ℝ} {v : ℝ≥0}
    (hg_sub : HasSubgaussianMGF (fun x ↦ g x - ∫ y, g y ∂μ) v μ) (hh0 : 0 ≤ᵐ[μ] h)
    (hh : Integrable h μ) (hhlog : Integrable (fun x ↦ h x * Real.log (h x)) μ) {E_h : ℝ}
    (hEnt : μ.entropy h ≤ E_h) :
    |cov[h, g; μ]| ≤ √(2 * (v : ℝ) * (∫ x, h x ∂μ) * E_h) := by
  have hg_int : Integrable g μ := by
    have heq : g = fun x ↦ (g x - ∫ y, g y ∂μ) + ∫ y, g y ∂μ := funext fun x ↦ by ring
    rw [heq]
    exact hg_sub.integrable.add (integrable_const _)
  have hmul_int := hg_sub.integrable_mul_of_nonneg hh0 hh hhlog
  rw [covariance_eq_integral_mul_sub hg_int hmul_int]
  exact hg_sub.abs_integral_mul_le_of_entropy_le hh0 hh hhlog hEnt

end SubgaussianDuality

end ProbabilityTheory

/-! ### Part 2: Integrability and general entropy-input bounds under LSI -/

namespace MeasureTheory.Measure

section SmoothObservable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Integrability of `f ^ 2 * (g - ∫ g ∂μ)` under LSI.** If `μ` satisfies
`LogSobolevInequality C` (`0 ≤ C`), `f ^ 2` and `f ^ 2 * log (f ^ 2)` are `μ`-integrable, and
`g : E → ℝ` is smooth with `‖fderiv ℝ g x‖ ≤ L`, then `x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ)` is
`μ`-integrable. -/
theorem LogSobolevInequality.integrable_sq_mul_sub_integral {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    Integrable (fun x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ)) μ := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  let L' : ℝ≥0 := ⟨L, (norm_nonneg (fderiv ℝ g 0)).trans (hgd 0)⟩
  have hsub := LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le
    (C := C') (K := L') hLSI hg hgd
  exact hsub.integrable_mul_of_nonneg (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log

/-- **Integrability of `f ^ 2 * g` under LSI.** Under the hypotheses of
`integrable_sq_mul_sub_integral`, the product `x ↦ f x ^ 2 * g x` is `μ`-integrable. -/
theorem LogSobolevInequality.integrable_sq_mul {C : ℝ} (hLSI : μ.LogSobolevInequality C)
    (hC : 0 ≤ C) {f g : E → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    Integrable (fun x ↦ f x ^ 2 * g x) μ := by
  have hsub := hLSI.integrable_sq_mul_sub_integral hC hf2 hf2log hg hgd
  have heq : (fun x ↦ f x ^ 2 * g x) =
      fun x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ) + (∫ y, g y ∂μ) * f x ^ 2 :=
    funext fun x ↦ by ring
  rw [heq]
  exact hsub.add (hf2.const_mul _)

/-- **Ledoux's covariance–entropy inequality (entropy-input integral form).** If `μ` satisfies
`LogSobolevInequality C` (`0 ≤ C`), `μ.entropy (fun x ↦ f x ^ 2) ≤ E_f`, and `g : E → ℝ` is
smooth with `‖fderiv ℝ g x‖ ≤ L`, then
`|∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤ L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f)`. -/
theorem LogSobolevInequality.abs_integral_sq_mul_sub_le_of_entropy_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {E_f : ℝ} (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ E_f)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤
      L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) := by
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ g 0)).trans (hgd 0)
  let C' : ℝ≥0 := ⟨C, hC⟩
  let L' : ℝ≥0 := ⟨L, hL⟩
  have hsub := LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le
    (C := C') (K := L') hLSI hg hgd
  have hbound := hsub.abs_integral_mul_le_of_entropy_le
    (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log hEnt
  refine hbound.trans_eq ?_
  have hcoe : ((C' * L' ^ 2 : ℝ≥0) : ℝ) = C * L ^ 2 := by push_cast; rfl
  rw [hcoe, show 2 * (C * L ^ 2) * (∫ x, f x ^ 2 ∂μ) * E_f =
      L ^ 2 * (2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) by ring,
    Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

/-- **Ledoux's covariance–entropy inequality (entropy-input covariance form).** Under the
hypotheses of `abs_integral_sq_mul_sub_le_of_entropy_le`,
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le_of_entropy_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {E_f : ℝ} (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ E_f)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) := by
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ g 0)).trans (hgd 0)
  let C' : ℝ≥0 := ⟨C, hC⟩
  let L' : ℝ≥0 := ⟨L, hL⟩
  have hsub := LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le
    (C := C') (K := L') hLSI hg hgd
  have hbound := hsub.abs_covariance_le_of_entropy_le
    (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log hEnt
  have hcoe : ((C' * L' ^ 2 : ℝ≥0) : ℝ) = C * L ^ 2 := by push_cast; rfl
  refine hbound.trans_eq ?_
  rw [hcoe, show 2 * (C * L ^ 2) * (∫ x, f x ^ 2 ∂μ) * E_f =
      L ^ 2 * (2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) by ring,
    Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

end SmoothObservable

section LipschitzObservable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Integrability of `f ^ 2 * (g - ∫ g ∂μ)` for Lipschitz `g` under LSI.** On a
finite-dimensional real Borel normed space `E`, if `μ.LogSobolevInequality C` (`0 ≤ C`),
`f ^ 2` and `f ^ 2 * log (f ^ 2)` are `μ`-integrable, and `g : E → ℝ` is `L`-Lipschitz, then
`x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ)` is `μ`-integrable. -/
theorem LogSobolevInequality.integrable_sq_mul_sub_integral_of_lipschitz {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    Integrable (fun x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ)) μ :=
  (LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_lipschitzWith (C := ⟨C, hC⟩) hLSI
    hg).integrable_mul_of_nonneg (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log

/-- **Integrability of `f ^ 2 * g` for Lipschitz `g` under LSI.** Under the hypotheses of
`integrable_sq_mul_sub_integral_of_lipschitz`, `x ↦ f x ^ 2 * g x` is `μ`-integrable. -/
theorem LogSobolevInequality.integrable_sq_mul_of_lipschitz {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    Integrable (fun x ↦ f x ^ 2 * g x) μ := by
  have hsub := hLSI.integrable_sq_mul_sub_integral_of_lipschitz hC hf2 hf2log hg
  have heq : (fun x ↦ f x ^ 2 * g x) =
      fun x ↦ f x ^ 2 * (g x - ∫ y, g y ∂μ) + (∫ y, g y ∂μ) * f x ^ 2 :=
    funext fun x ↦ by ring
  rw [heq]
  exact hsub.add (hf2.const_mul _)

/-- **Covariance–entropy inequality for Lipschitz `g` (entropy-input integral form).** On a
finite-dimensional real Borel normed space `E`, if `μ.LogSobolevInequality C` (`0 ≤ C`),
`μ.entropy (fun x ↦ f x ^ 2) ≤ E_f`, and `g` is `L`-Lipschitz, then
`|∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤ L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f)`. -/
theorem LogSobolevInequality.abs_integral_sq_mul_sub_le_lipschitz {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {E_f : ℝ} (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ E_f)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    |∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤
      (L : ℝ) * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hsub := LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_lipschitzWith
    (C := C') hLSI hg
  have hbound := hsub.abs_integral_mul_le_of_entropy_le
    (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log hEnt
  refine hbound.trans_eq ?_
  have hcoe : ((C' * L ^ 2 : ℝ≥0) : ℝ) = C * (L : ℝ) ^ 2 := by push_cast; rfl
  rw [hcoe, show 2 * (C * (L : ℝ) ^ 2) * (∫ x, f x ^ 2 ∂μ) * E_f =
      (L : ℝ) ^ 2 * (2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) by ring,
    Real.sqrt_mul (sq_nonneg (L : ℝ)), Real.sqrt_sq L.coe_nonneg]

/-- **Covariance–entropy inequality for Lipschitz `g` (entropy-input covariance form).** Under the
hypotheses of `abs_integral_sq_mul_sub_le_lipschitz`,
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ L * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le_lipschitz {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {E_f : ℝ} (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ E_f)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      (L : ℝ) * √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hsub := LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_lipschitzWith
    (C := C') hLSI hg
  have hbound := hsub.abs_covariance_le_of_entropy_le
    (.of_forall fun x ↦ sq_nonneg (f x)) hf2 hf2log hEnt
  refine hbound.trans_eq ?_
  have hcoe : ((C' * L ^ 2 : ℝ≥0) : ℝ) = C * (L : ℝ) ^ 2 := by push_cast; rfl
  rw [hcoe, show 2 * (C * (L : ℝ) ^ 2) * (∫ x, f x ^ 2 ∂μ) * E_f =
      (L : ℝ) ^ 2 * (2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) by ring,
    Real.sqrt_mul (sq_nonneg (L : ℝ)), Real.sqrt_sq L.coe_nonneg]

end LipschitzObservable

/-! ### Part 3: Energy-form, smooth `C^∞`, and 1D specializations -/

section EnergyAndSmooth

private lemma sqrt_factor_energy {C C_f B A L : ℝ} (hC : 0 ≤ C) (hCf : 0 ≤ C_f) (hB : 0 ≤ B) :
    L * √(2 * C * B * (C_f * A)) = √(2 * C * C_f) * L * √B * √A := by
  rw [show 2 * C * B * (C_f * A) = (2 * C * C_f * B) * A by ring,
    Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Energy-input covariance–entropy inequality (integral form).** If `μ.LogSobolevInequality C`
(`0 ≤ C`), `μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ` (`0 ≤ C_f`), and
`g : E → ℝ` is smooth with `‖fderiv ℝ g x‖ ≤ L`, then
`|∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤ √(2 * C * C_f) * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`.
This applies directly to `C¹` functions whenever a `C¹` log-Sobolev inequality is available. -/
theorem LogSobolevInequality.abs_integral_sq_mul_sub_le_of_energy {C C_f : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) (hCf : 0 ≤ C_f) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤
      √(2 * C * C_f) * L * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hB : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (f x)
  exact (hLSI.abs_integral_sq_mul_sub_le_of_entropy_le hC hf2 hf2log hEnt hg hgd).trans_eq
    (sqrt_factor_energy hC hCf hB)

/-- **Energy-input covariance–entropy inequality (covariance form).** Under the hypotheses of
`abs_integral_sq_mul_sub_le_of_energy`,
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ √(2 * C * C_f) * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le_of_energy {C C_f : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) (hCf : 0 ≤ C_f) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      √(2 * C * C_f) * L * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hB : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (f x)
  exact (hLSI.abs_covariance_sq_le_of_entropy_le hC hf2 hf2log hEnt hg hgd).trans_eq
    (sqrt_factor_energy hC hCf hB)

/-- **Smooth covariance–entropy inequality (Ledoux's bound, integral form).** If `μ` satisfies
`LogSobolevInequality C` (`0 ≤ C`), `f : E → ℝ` is smooth with `‖fderiv ℝ f ·‖ ∈ L²(μ)` and
`f ^ 2`, `f ^ 2 * log (f ^ 2)` integrable, and `g : E → ℝ` is smooth with `‖fderiv ℝ g x‖ ≤ L`,
then
`|∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤ 2 * C * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_integral_sq_mul_sub_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |∫ x, f x ^ 2 * (g x - ∫ y, g y ∂μ) ∂μ| ≤
      2 * C * L * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hEnt := hLSI.apply f hf hdf hf2 hf2log
  have hbound := hLSI.abs_integral_sq_mul_sub_le_of_energy hC (by linarith) hf2 hf2log hEnt hg hgd
  refine hbound.trans_eq ?_
  rw [show 2 * C * (2 * C) = (2 * C) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- **Smooth covariance–entropy inequality (Ledoux's bound, covariance form).** Under the
hypotheses of `abs_integral_sq_mul_sub_le`,
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ 2 * C * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      2 * C * L * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hEnt := hLSI.apply f hf hdf hf2 hf2log
  have hbound := hLSI.abs_covariance_sq_le_of_energy hC (by linarith) hf2 hf2log hEnt hg hgd
  refine hbound.trans_eq ?_
  rw [show 2 * C * (2 * C) = (2 * C) ^ 2 by ring, Real.sqrt_sq (by linarith)]

end EnergyAndSmooth

section EnergyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Energy-input covariance–entropy inequality for Lipschitz `g`.** On a finite-dimensional
real Borel normed space `E`, if `μ.LogSobolevInequality C` (`0 ≤ C`),
`μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ` (`0 ≤ C_f`), and `g` is
`L`-Lipschitz, then
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ √(2 * C * C_f) * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le_of_energy_lipschitz {C C_f : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) (hCf : 0 ≤ C_f) {f g : E → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      √(2 * C * C_f) * (L : ℝ) * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hB : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (f x)
  exact (hLSI.abs_covariance_sq_le_lipschitz hC hf2 hf2log hEnt hg).trans_eq
    (sqrt_factor_energy hC hCf hB)

/-- **Smooth-by-Lipschitz covariance–entropy inequality.** Under `LogSobolevInequality C` (`0 ≤ C`)
on a finite-dimensional real Borel normed space `E`, for smooth `f` with `‖fderiv ℝ f ·‖ ∈ L²(μ)`
and `f ^ 2`, `f ^ 2 * log (f ^ 2)` integrable, and any `L`-Lipschitz `g : E → ℝ`,
`|cov[fun x ↦ f x ^ 2, g; μ]| ≤ 2 * C * L * √(∫ f ^ 2 ∂μ) * √(∫ ‖Df‖ ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_le_of_lipschitz {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {L : ℝ≥0} (hg : LipschitzWith L g) :
    |cov[fun x ↦ f x ^ 2, g; μ]| ≤
      2 * C * (L : ℝ) * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hEnt := hLSI.apply f hf hdf hf2 hf2log
  have hbound := hLSI.abs_covariance_sq_le_of_energy_lipschitz hC (by linarith) hf2 hf2log hEnt hg
  refine hbound.trans_eq ?_
  rw [show 2 * C * (2 * C) = (2 * C) ^ 2 by ring, Real.sqrt_sq (by linarith)]

end EnergyLipschitz

section OneDim

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma norm_fderiv_id_real_le_one (x : ℝ) : ‖fderiv ℝ (id : ℝ → ℝ) x‖ ≤ 1 := by
  rw [fderiv_id]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_fderiv_real_sq_eq_deriv_sq (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ ^ 2 = deriv f x ^ 2 := by
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs]

/-- **One-dimensional covariance–entropy inequality (`g = id`, entropy-input form).** For a
probability measure `μ` on `ℝ` satisfying `LogSobolevInequality C` (`0 ≤ C`) and any `f : ℝ → ℝ`
with `f ^ 2`, `f ^ 2 * log (f ^ 2)` integrable and `μ.entropy (fun x ↦ f x ^ 2) ≤ E_f`,
`|cov[fun x ↦ f x ^ 2, id; μ]| ≤ √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f)`. -/
theorem LogSobolevInequality.abs_covariance_sq_id_le_of_entropy_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    {E_f : ℝ} (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ E_f) :
    |cov[fun x ↦ f x ^ 2, id; μ]| ≤ √(2 * C * (∫ x, f x ^ 2 ∂μ) * E_f) := by
  simpa only [one_mul] using
    hLSI.abs_covariance_sq_le_of_entropy_le hC hf2 hf2log hEnt contDiff_id
      norm_fderiv_id_real_le_one

/-- **One-dimensional covariance–entropy inequality (`g = id`, energy-input form).** If
`μ.LogSobolevInequality C` (`0 ≤ C`) on `ℝ` and `μ.entropy (f ^ 2) ≤ C_f * ∫ deriv f ^ 2 ∂μ`
(`0 ≤ C_f`), then
`|cov[fun x ↦ f x ^ 2, id; μ]| ≤ √(2 * C * C_f) * √(∫ f ^ 2 ∂μ) * √(∫ deriv f ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_id_le_of_energy {C C_f : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) (hCf : 0 ≤ C_f) {f : ℝ → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hEnt : μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, deriv f x ^ 2 ∂μ) :
    |cov[fun x ↦ f x ^ 2, id; μ]| ≤
      √(2 * C * C_f) * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, deriv f x ^ 2 ∂μ) := by
  have hEnt' : μ.entropy (fun x ↦ f x ^ 2) ≤ C_f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    simpa only [norm_fderiv_real_sq_eq_deriv_sq] using hEnt
  simpa only [mul_one, norm_fderiv_real_sq_eq_deriv_sq] using
    hLSI.abs_covariance_sq_le_of_energy hC hCf hf2 hf2log hEnt' contDiff_id
      norm_fderiv_id_real_le_one

/-- **One-dimensional smooth covariance–entropy inequality (`g = id`).** If
`μ.LogSobolevInequality C` (`0 ≤ C`) on `ℝ` and `f : ℝ → ℝ` is smooth with `deriv f ∈ L²(μ)` and
`f ^ 2`, `f ^ 2 * log (f ^ 2)` integrable, then
`|cov[fun x ↦ f x ^ 2, id; μ]| ≤ 2 * C * √(∫ f ^ 2 ∂μ) * √(∫ deriv f ^ 2 ∂μ)`. -/
theorem LogSobolevInequality.abs_covariance_sq_id_le {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (deriv f) 2 μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ) :
    |cov[fun x ↦ f x ^ 2, id; μ]| ≤
      2 * C * √(∫ x, f x ^ 2 ∂μ) * √(∫ x, deriv f x ^ 2 ∂μ) := by
  have hdf' : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ := by
    have hnorm : (fun x ↦ ‖fderiv ℝ f x‖) = fun x ↦ ‖deriv f x‖ :=
      funext fun x ↦ (norm_deriv_eq_norm_fderiv).symm
    rw [hnorm]
    exact hdf.norm
  simpa only [mul_one, norm_fderiv_real_sq_eq_deriv_sq] using
    hLSI.abs_covariance_sq_le hC hf hdf' hf2 hf2log contDiff_id norm_fderiv_id_real_le_one

end OneDim

/-! ### Part 4: Gaussian non-vacuity, sharpness equality, and Rademacher counterexample -/

section Witnesses

private lemma abs_mul_log_le_one_add_sq {u : ℝ} (hu : 0 ≤ u) :
    |u * Real.log u| ≤ 1 + u ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hlog
      have hmul : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog hu_pos.le
      rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
      have hnonpos : u * Real.log u ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu_pos.le (Real.log_nonpos hu_pos.le hu1)
      rw [abs_of_nonpos hnonpos]
      nlinarith [sq_nonneg u]
    · have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have hnonneg : 0 ≤ u * Real.log u := mul_nonneg hu_pos.le (Real.log_nonneg hu1.le)
      rw [abs_of_nonneg hnonneg]
      nlinarith [mul_le_mul_of_nonneg_left hlog hu_pos.le]

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  have he1 : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal 0 1) := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have he2 : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 0 1) := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  refine ((he1.add he2).const_mul (Nat.factorial k : ℝ)).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |x| ^ k / (Nat.factorial k : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have h2 : |x| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |x| := by
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  dsimp only [Pi.add_apply]
  exact h2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma integrable_add_one_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ (x + 1) ^ 2) (gaussianReal 0 1) := by
  have heq : (fun x : ℝ ↦ (x + 1) ^ 2) = fun x ↦ x ^ 2 + 2 * x ^ 1 + 1 :=
    funext fun x ↦ by simp; ring
  rw [heq]
  exact ((integrable_pow_gaussianReal 2).fun_add
    ((integrable_pow_gaussianReal 1).const_mul 2)).fun_add (integrable_const 1)

private lemma integrable_add_one_sq_mul_log_gaussianReal :
    Integrable (fun x : ℝ ↦ (x + 1) ^ 2 * Real.log ((x + 1) ^ 2)) (gaussianReal 0 1) := by
  have h4 : Integrable (fun x : ℝ ↦ (x + 1) ^ 4) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ (x + 1) ^ 4) =
        fun x ↦ x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 4 * x ^ 1 + 1 :=
      funext fun x ↦ by simp; ring
    rw [heq]
    exact ((((integrable_pow_gaussianReal 4).fun_add
      ((integrable_pow_gaussianReal 3).const_mul 4)).fun_add
      ((integrable_pow_gaussianReal 2).const_mul 6)).fun_add
      ((integrable_pow_gaussianReal 1).const_mul 4)).fun_add
      (integrable_const 1)
  refine ((integrable_const (1 : ℝ)).fun_add h4).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle := abs_mul_log_le_one_add_sq (sq_nonneg (x + 1))
  simpa only [show ((x + 1) ^ 2) ^ 2 = (x + 1) ^ 4 by ring] using hle

/-- Exact covariance calculation `cov[fun x ↦ (x + 1) ^ 2, id; gaussianReal 0 1] = 2`. -/
theorem covariance_add_one_sq_id_gaussianReal :
    cov[fun x : ℝ ↦ (x + 1) ^ 2, id; gaussianReal 0 1] = 2 := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hid : Integrable (id : ℝ → ℝ) γ := by
    change Integrable (fun x : ℝ ↦ x) γ
    simpa only [pow_one] using integrable_pow_gaussianReal 1
  have hid_int : ∫ y : ℝ, id y ∂γ = 0 := by
    simpa only [id_eq] using integral_id_gaussianReal (μ := 0) (v := 1)
  have h12 : Integrable (fun x : ℝ ↦ x ^ 3 + 2 * x ^ 2) γ :=
    (integrable_pow_gaussianReal 3).fun_add ((integrable_pow_gaussianReal 2).const_mul 2)
  have hmul : Integrable (fun x : ℝ ↦ (x + 1) ^ 2 * (id x - ∫ y, id y ∂γ)) γ := by
    rw [hid_int]
    have heq : (fun x : ℝ ↦ (x + 1) ^ 2 * (id x - 0)) =
        fun x ↦ x ^ 3 + 2 * x ^ 2 + x ^ 1 := funext fun x ↦ by simp; ring
    rw [heq]
    exact h12.fun_add (integrable_pow_gaussianReal 1)
  rw [ProbabilityTheory.covariance_eq_integral_mul_sub hid hmul, hid_int]
  have heq : (fun x : ℝ ↦ (x + 1) ^ 2 * (id x - 0)) =
      fun x ↦ x ^ 3 + 2 * x ^ 2 + x ^ 1 := funext fun x ↦ by simp; ring
  rw [heq, integral_add h12 (integrable_pow_gaussianReal 1),
    integral_add (integrable_pow_gaussianReal 3) ((integrable_pow_gaussianReal 2).const_mul 2),
    integral_const_mul]
  have hx1 : ∫ x : ℝ, x ^ 1 ∂γ = 0 := by
    simp only [pow_one]
    exact integral_id_gaussianReal (μ := 0) (v := 1)
  have hx2 : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by simpa using integral_sq_gaussianReal 0 1
  have hx3 : ∫ x : ℝ, x ^ 3 ∂γ = 0 := by
    simpa [centralMoment] using centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  rw [hx1, hx2, hx3]
  norm_num

/-- Exact covariance calculation `cov[fun x ↦ exp (a * x / 2) ^ 2, id; gaussianReal 0 1] =
a * exp (a ^ 2 / 2)`. -/
theorem covariance_exp_half_sq_id_gaussianReal (a : ℝ) :
    cov[fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2, id; gaussianReal 0 1] =
      a * Real.exp (a ^ 2 / 2) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hid : Integrable (id : ℝ → ℝ) γ := by
    change Integrable (fun x : ℝ ↦ x) γ
    simpa only [pow_one] using integrable_pow_gaussianReal 1
  have hid_int : ∫ y : ℝ, id y ∂γ = 0 := by
    simpa only [id_eq] using integral_id_gaussianReal (μ := 0) (v := 1)
  have hmul_eq : (fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2 * (id x - 0)) =
      fun x ↦ x * Real.exp (a * x) := by
    ext x
    rw [id_eq, sub_zero, pow_two, ← Real.exp_add, show a * x / 2 + a * x / 2 = a * x by ring,
      mul_comm]
  have hmul : Integrable (fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2 * (id x - ∫ y, id y ∂γ)) γ := by
    rw [hid_int, hmul_eq]
    exact gaussian_x_exp_integrable a
  rw [ProbabilityTheory.covariance_eq_integral_mul_sub hid hmul, hid_int, hmul_eq,
    gaussian_x_exp_integral]

/-- **Gaussian non-vacuity and sharpness witness.** Under `gaussianReal 0 1` (which satisfies
`LogSobolevInequality 1`):
1. `f x = x + 1` and `g = id` have strictly positive covariance `2` and satisfy the smooth
   covariance–entropy bound (`2 ≤ 2 * √2`).
2. For every `a : ℝ`, `f₀ x = exp (a * x / 2)` and `g = id` attain exact equality in both the
   entropy-input and smooth gradient-energy covariance–entropy bounds (with positive covariance
   when `a > 0`), so neither constant (`√2` or `2`) nor the Gaussian LSI constant `1` can be
   improved. -/
theorem exists_gaussian_covariance_entropy_witness :
    (gaussianReal 0 1).LogSobolevInequality 1 ∧
      (cov[fun x : ℝ ↦ (x + 1) ^ 2, id; gaussianReal 0 1] = 2 ∧
        0 < |cov[fun x : ℝ ↦ (x + 1) ^ 2, id; gaussianReal 0 1]| ∧
        |cov[fun x : ℝ ↦ (x + 1) ^ 2, id; gaussianReal 0 1]| ≤
          2 * 1 * √(∫ x, (x + 1) ^ 2 ∂gaussianReal 0 1) *
            √(∫ x, deriv (fun y : ℝ ↦ y + 1) x ^ 2 ∂gaussianReal 0 1)) ∧
      (∀ a : ℝ,
        |cov[fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2, id; gaussianReal 0 1]| =
          √(2 * 1 * (∫ x, Real.exp (a * x / 2) ^ 2 ∂gaussianReal 0 1) *
            (gaussianReal 0 1).entropy (fun x ↦ Real.exp (a * x / 2) ^ 2)) ∧
        |cov[fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2, id; gaussianReal 0 1]| =
          2 * 1 * √(∫ x, Real.exp (a * x / 2) ^ 2 ∂gaussianReal 0 1) *
            √(∫ x, deriv (fun y : ℝ ↦ Real.exp (a * y / 2)) x ^ 2 ∂gaussianReal 0 1)) := by
  have hLSI : (gaussianReal 0 1).LogSobolevInequality 1 :=
    ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one
  refine ⟨hLSI, ⟨covariance_add_one_sq_id_gaussianReal, ?_, ?_⟩, fun a ↦ ?_⟩
  · rw [covariance_add_one_sq_id_gaussianReal]
    norm_num
  · have hf : ContDiff ℝ ∞ (fun y : ℝ ↦ y + 1) := by fun_prop
    have hdf : MemLp (deriv (fun y : ℝ ↦ y + 1)) 2 (gaussianReal 0 1) := by
      have hd : deriv (fun y : ℝ ↦ y + 1) = fun _ ↦ 1 := by
        ext y; simp
      rw [hd]
      exact memLp_const 1
    exact hLSI.abs_covariance_sq_id_le zero_le_one hf hdf
      integrable_add_one_sq_gaussianReal integrable_add_one_sq_mul_log_gaussianReal
  · set γ : Measure ℝ := gaussianReal 0 1
    have hint_sq : ∫ x, Real.exp (a * x / 2) ^ 2 ∂γ = Real.exp (a ^ 2 / 2) := by
      have heq : (fun x : ℝ ↦ Real.exp (a * x / 2) ^ 2) = fun x ↦ Real.exp (a * x) := by
        ext x; rw [pow_two, ← Real.exp_add, show a * x / 2 + a * x / 2 = a * x by ring]
      rw [heq]
      exact gaussian_exp_integral a
    have hent : γ.entropy (fun x ↦ Real.exp (a * x / 2) ^ 2) =
        (a ^ 2 / 2) * Real.exp (a ^ 2 / 2) :=
      entropy_exp_half_sq_gaussianReal a
    have henergy : ∫ x, deriv (fun y : ℝ ↦ Real.exp (a * y / 2)) x ^ 2 ∂γ =
        (a ^ 2 / 4) * Real.exp (a ^ 2 / 2) := by
      simpa only [norm_fderiv_real_sq_eq_deriv_sq] using
        integral_sq_norm_fderiv_exp_half_gaussianReal a
    rw [covariance_exp_half_sq_id_gaussianReal a, hint_sq, hent, henergy]
    have hexp_pos : 0 < Real.exp (a ^ 2 / 2) := Real.exp_pos _
    rw [abs_mul, abs_of_pos hexp_pos]
    constructor
    · rw [show 2 * 1 * Real.exp (a ^ 2 / 2) * (a ^ 2 / 2 * Real.exp (a ^ 2 / 2)) =
          (a * Real.exp (a ^ 2 / 2)) ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hexp_pos]
    · rw [show a ^ 2 / 4 * Real.exp (a ^ 2 / 2) = (a / 2) ^ 2 * Real.exp (a ^ 2 / 2) by ring,
        Real.sqrt_mul (sq_nonneg (a / 2)), Real.sqrt_sq_eq_abs]
      calc |a| * Real.exp (a ^ 2 / 2)
          = 2 * 1 * |a / 2| * (√(Real.exp (a ^ 2 / 2)) * √(Real.exp (a ^ 2 / 2))) := by
            rw [Real.mul_self_sqrt hexp_pos.le, abs_div, abs_two]; ring
        _ = 2 * 1 * √(Real.exp (a ^ 2 / 2)) * (|a / 2| * √(Real.exp (a ^ 2 / 2))) := by ring

private lemma integrable_rademacherMeasure (g : ℝ → ℝ) :
    Integrable g InformationTheory.rademacherMeasure := by
  have hd (a : ℝ) : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac a) := by
    rw [ENNReal.smul_def]
    exact (integrable_dirac (a := a) (f := g) (by simp)).smul_measure ENNReal.coe_ne_top
  rw [InformationTheory.rademacherMeasure_def]
  exact (hd 1).add_measure (hd (-1))

private lemma integral_rademacherMeasure_eq (g : ℝ → ℝ) :
    ∫ x, g x ∂InformationTheory.rademacherMeasure = (g 1 + g (-1)) / 2 := by
  have hd (a : ℝ) : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac a) := by
    rw [ENNReal.smul_def]
    exact (integrable_dirac (a := a) (f := g) (by simp)).smul_measure ENNReal.coe_ne_top
  rw [InformationTheory.rademacherMeasure_def, integral_add_measure (hd 1) (hd (-1)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  change (2⁻¹ : ℝ≥0) • g 1 + (2⁻¹ : ℝ≥0) • g (-1) = (g 1 + g (-1)) / 2
  rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  push_cast; ring

private noncomputable def rademacherTransition (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1 / 2)

private lemma ae_norm_fderiv_rademacherTransition_eq_zero :
    ∀ᵐ x ∂InformationTheory.rademacherMeasure, ‖fderiv ℝ rademacherTransition x‖ = 0 := by
  have hd_one : fderiv ℝ rademacherTransition 1 = 0 := by
    have hev : rademacherTransition =ᶠ[nhds 1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact Real.smoothTransition.one_of_one_le (by simp at hx; linarith)
    rw [hev.fderiv_eq]; simp
  have hd_neg : fderiv ℝ rademacherTransition (-1) = 0 := by
    have hev : rademacherTransition =ᶠ[nhds (-1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)] with x hx
      exact Real.smoothTransition.zero_of_nonpos (by simp at hx; linarith)
    rw [hev.fderiv_eq]; simp
  rw [InformationTheory.rademacherMeasure_def]
  refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp [hd_one])
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp [hd_neg])

/-- **Counterexample without LSI and Dirac boundary check.** On `ℝ`, the symmetric Rademacher
measure `InformationTheory.rademacherMeasure` (which fails `LogSobolevInequality` for every `C`)
admits smooth functions `f, g : ℝ → ℝ` with `‖fderiv ℝ g x‖ ≤ 1`, `∫ ‖fderiv ℝ f x‖ ^ 2 dμ = 0`,
and `cov[fun x ↦ f x ^ 2, g; μ] = 1 / 2`, so the smooth covariance–gradient inequality fails for
every constant `C : ℝ`; by contrast, the covariance vanishes identically for any Dirac measure. -/
theorem exists_rademacher_covariance_gradient_counterexample :
    (∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ 1) ∧
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂InformationTheory.rademacherMeasure = 0 ∧
      cov[fun x ↦ f x ^ 2, g; InformationTheory.rademacherMeasure] = 1 / 2 ∧
      ∀ C : ℝ, ¬ (|cov[fun x ↦ f x ^ 2, g; InformationTheory.rademacherMeasure]| ≤
        2 * C * 1 * √(∫ x, f x ^ 2 ∂InformationTheory.rademacherMeasure) *
          √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂InformationTheory.rademacherMeasure))) ∧
    (∀ x₀ : ℝ, ∀ f g : ℝ → ℝ,
      cov[fun x ↦ f x ^ 2, g; Measure.dirac x₀] = 0) := by
  refine ⟨⟨rademacherTransition, id, ?_, contDiff_id, norm_fderiv_id_real_le_one, ?_, ?_, ?_⟩, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact integral_eq_zero_of_ae (ae_norm_fderiv_rademacherTransition_eq_zero.mono fun _ hx ↦ by
      simp [hx])
  · have hid : Integrable (id : ℝ → ℝ) InformationTheory.rademacherMeasure :=
      integrable_rademacherMeasure id
    have hmul : Integrable (fun x ↦ rademacherTransition x ^ 2 *
        (id x - ∫ y, id y ∂InformationTheory.rademacherMeasure))
        InformationTheory.rademacherMeasure :=
      integrable_rademacherMeasure _
    rw [ProbabilityTheory.covariance_eq_integral_mul_sub hid hmul,
      integral_rademacherMeasure_eq id, integral_rademacherMeasure_eq]
    have h1 : rademacherTransition 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hneg : rademacherTransition (-1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [h1, hneg]
  · intro C hle
    have hgrad : ∫ x, ‖fderiv ℝ rademacherTransition x‖ ^ 2 ∂InformationTheory.rademacherMeasure =
        0 :=
      integral_eq_zero_of_ae (ae_norm_fderiv_rademacherTransition_eq_zero.mono fun _ hx ↦ by
        simp [hx])
    have hid : Integrable (id : ℝ → ℝ) InformationTheory.rademacherMeasure :=
      integrable_rademacherMeasure id
    have hmul : Integrable (fun x ↦ rademacherTransition x ^ 2 *
        (id x - ∫ y, id y ∂InformationTheory.rademacherMeasure))
        InformationTheory.rademacherMeasure :=
      integrable_rademacherMeasure _
    have hcov : cov[fun x ↦ rademacherTransition x ^ 2, id; InformationTheory.rademacherMeasure] =
        1 / 2 := by
      rw [ProbabilityTheory.covariance_eq_integral_mul_sub hid hmul,
        integral_rademacherMeasure_eq id, integral_rademacherMeasure_eq]
      have h1 : rademacherTransition 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hneg : rademacherTransition (-1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp [h1, hneg]
    rw [hgrad, hcov] at hle
    norm_num at hle
  · intro x₀ f g
    simp [ProbabilityTheory.covariance]

end Witnesses

end MeasureTheory.Measure
