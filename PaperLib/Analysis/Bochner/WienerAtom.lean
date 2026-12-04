module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Modulated Cesàro Frequency Averages and Wiener's Atomic Mass Theorem

Averaging a modulated characteristic function over expanding symmetric frequency windows `[-T, T]`
converts oscillating complex exponentials into dilations of `Real.sinc`, isolating individual point
masses and, after measure symmetrization, the sum of squared atomic masses:

1. **Modulated Cesàro averages and symmetrization**: `MeasureTheory.charFunCesaroAvg` on `ℝ` and
   additive convolution with reflection `MeasureTheory.Measure.symmetrize` (`μ ∗ μ.map Neg.neg`).
2. **Translation reduction and sinc representation**: reduction to `x₀ = 0`, uniform bound
   `‖charFunCesaroAvg μ x₀ T‖ ≤ μ.real Set.univ`, and exact spatial sinc integral for `0 < T`.
3. **Paul Lévy's point-mass recovery formula**: recovery of singleton masses `μ.real {x₀}` on `ℝ`
   and affine hyperplane masses `μ.real {x : E | inner ℝ x v = c}` on real inner-product spaces.
4. **Symmetrized measure characteristic function and origin atom**: `charFun μ.symmetrize t =
   ‖charFun μ t‖ ^ 2`, summability of `(μ.real {x}) ^ 2`, and `μ.symmetrize.real {0} =
   ∑' x, (μ.real {x}) ^ 2`.
5. **Wiener's atomic mass theorem and atomlessness criteria**: quadratic Cesàro limit
   `∑' x, (μ.real {x}) ^ 2`, equivalence with `NullSingletonClass μ`, Riemann–Lebesgue atomlessness
   corollary, and `TauCeti.bochnerMeasure` counterparts.
6. **Separation witnesses**: pure point masses `Measure.dirac x₀` versus the standard Gaussian
   `ProbabilityTheory.gaussianReal 0 1` and uniform `volume.restrict (Set.Icc 0 1)` laws.

## Main declarations

* `MeasureTheory.charFunCesaroAvg`, `MeasureTheory.charFunCesaroAvg_def`,
  `MeasureTheory.charFunCesaroAvg_zero_left`, `MeasureTheory.charFunCesaroAvg_zero_right`,
  `MeasureTheory.charFunCesaroAvg_zero_measure`, `MeasureTheory.charFunCesaroAvg_neg_right`.
* `MeasureTheory.Measure.symmetrize`, `MeasureTheory.Measure.symmetrize_def`,
  `MeasureTheory.Measure.isFiniteMeasure_symmetrize`,
  `MeasureTheory.Measure.isProbabilityMeasure_symmetrize`,
  `MeasureTheory.Measure.symmetrize_zero`, `MeasureTheory.Measure.symmetrize_dirac`.
* `MeasureTheory.charFun_map_sub_const`, `MeasureTheory.charFunCesaroAvg_eq_map_sub`,
  `MeasureTheory.norm_charFunCesaroAvg_le`, `MeasureTheory.charFunCesaroAvg_eq_integral_sinc`,
  `MeasureTheory.charFunCesaroAvg_re`, `MeasureTheory.charFunCesaroAvg_im`,
  `MeasureTheory.charFunCesaroAvg_dirac`.
* `MeasureTheory.tendsto_integral_sinc_mul_sub_atTop`,
  `MeasureTheory.tendsto_charFunCesaroAvg_atTop`,
  `MeasureTheory.tendsto_charFunCesaroAvg_re_atTop`,
  `MeasureTheory.tendsto_cesaro_charFun_smul_atTop`,
  `MeasureTheory.tendsto_cesaro_charFun_smul_re_atTop`.
* `MeasureTheory.charFun_map_neg`, `MeasureTheory.charFun_symmetrize_eq_mul_conj`,
  `MeasureTheory.charFun_symmetrize`, `MeasureTheory.summable_measureReal_singleton_sq`,
  `MeasureTheory.tsum_measureReal_singleton_sq_le`,
  `MeasureTheory.symmetrize_apply_zero_eq_tsum_sq`,
  `MeasureTheory.symmetrize_measureReal_singleton_zero`.
* `MeasureTheory.tendsto_cesaro_norm_charFun_sq`,
  `MeasureTheory.nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq`,
  `MeasureTheory.forall_measure_singleton_eq_zero_iff_tendsto_cesaro_norm_charFun_sq`,
  `MeasureTheory.tendsto_cesaro_norm_charFun_sq_zero_of_tendsto_cocompact`,
  `MeasureTheory.nullSingletonClass_of_tendsto_charFun_cocompact`,
  `MeasureTheory.nullSingletonClass_of_tendsto_charFun_atBot_atTop`.
* `TauCeti.tendsto_cesaro_norm_sq_bochnerMeasure`,
  `TauCeti.nullSingletonClass_bochnerMeasure_iff_tendsto_cesaro_norm_sq`,
  `TauCeti.nullSingletonClass_bochnerMeasure_of_tendsto_cocompact`.
* `MeasureTheory.not_nullSingletonClass_dirac_wiener_atom`,
  `MeasureTheory.cesaro_norm_charFun_sq_dirac`,
  `MeasureTheory.tendsto_cesaro_norm_charFun_sq_dirac`,
  `MeasureTheory.exists_probabilityMeasure_not_nullSingletonClass_cesaro_eq_one`,
  `MeasureTheory.tendsto_charFun_gaussianReal_zero_one_cocompact`,
  `MeasureTheory.nullSingletonClass_gaussianReal_zero_one`,
  `MeasureTheory.tendsto_cesaro_norm_charFun_sq_gaussianReal_zero_one`,
  `MeasureTheory.isProbabilityMeasure_volume_restrict_Icc_zero_one`,
  `MeasureTheory.charFun_volume_restrict_Icc_zero_one`,
  `MeasureTheory.norm_charFun_volume_restrict_Icc_zero_one`,
  `MeasureTheory.tendsto_charFun_volume_restrict_Icc_zero_one_cocompact`,
  `MeasureTheory.nullSingletonClass_volume_restrict_Icc_zero_one`,
  `MeasureTheory.tendsto_cesaro_norm_charFun_sq_volume_restrict_Icc_zero_one`,
  `MeasureTheory.exists_probabilityMeasure_nullSingletonClass_cesaro_eq_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Modulated Cesàro frequency averages and measure symmetrization -/

/-- The modulated Cesàro frequency average of the characteristic function of a Borel measure `μ`
on `ℝ` at spatial point `x₀` over the symmetric frequency window `[-T, T]`, defined by
`(2 * T)⁻¹ * ∫ t in -T..T, exp (-(t * x₀ * I)) * charFun μ t` (vanishing at `T = 0`). -/
noncomputable def charFunCesaroAvg (μ : Measure ℝ) (x₀ T : ℝ) : ℂ :=
  ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, Complex.exp (-(t * x₀ * Complex.I)) * charFun μ t

/-- Explicit integral formula for `charFunCesaroAvg`. -/
theorem charFunCesaroAvg_def (μ : Measure ℝ) (x₀ T : ℝ) :
    charFunCesaroAvg μ x₀ T =
      ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, Complex.exp (-(t * x₀ * Complex.I)) * charFun μ t := by
  rfl

/-- At `x₀ = 0`, `charFunCesaroAvg` reduces to the unmodulated symmetric average of `charFun μ`. -/
theorem charFunCesaroAvg_zero_left (μ : Measure ℝ) (T : ℝ) :
    charFunCesaroAvg μ 0 T = ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, charFun μ t := by
  simp [charFunCesaroAvg_def]

/-- At frequency horizon `T = 0`, `charFunCesaroAvg` vanishes. -/
@[simp, grind =]
theorem charFunCesaroAvg_zero_right (μ : Measure ℝ) (x₀ : ℝ) :
    charFunCesaroAvg μ x₀ 0 = 0 := by
  simp [charFunCesaroAvg_def]

/-- The modulated Cesàro frequency average of the zero measure vanishes identically. -/
@[simp, grind =]
theorem charFunCesaroAvg_zero_measure (x₀ T : ℝ) :
    charFunCesaroAvg (0 : Measure ℝ) x₀ T = 0 := by
  simp [charFunCesaroAvg_def]

/-- `charFunCesaroAvg μ x₀ T` is an even function of the frequency horizon `T`. -/
theorem charFunCesaroAvg_neg_right (μ : Measure ℝ) (x₀ T : ℝ) :
    charFunCesaroAvg μ x₀ (-T) = charFunCesaroAvg μ x₀ T := by
  rw [charFunCesaroAvg_def, charFunCesaroAvg_def, neg_neg, mul_neg, Complex.ofReal_neg, inv_neg,
    intervalIntegral.integral_symm, neg_mul_neg]

namespace Measure

section SymmetrizeMonoid

variable {G : Type*} [MeasurableSpace G] [AddMonoid G] [Neg G]

/-- The symmetrization `μ ∗ (μ.map Neg.neg)` of a measure `μ` on a measurable additive monoid
equipped with negation, given by additive convolution of `μ` with its reflection under `Neg.neg`. -/
noncomputable def symmetrize (μ : Measure G) : Measure G :=
  μ ∗ (μ.map Neg.neg)

/-- Explicit convolution formula for `Measure.symmetrize`. -/
theorem symmetrize_def (μ : Measure G) :
    μ.symmetrize = μ ∗ (μ.map Neg.neg) := by
  rfl

/-- The symmetrization of a finite measure is finite. -/
instance isFiniteMeasure_symmetrize (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteMeasure μ.symmetrize := by
  rw [symmetrize_def]
  infer_instance

/-- The symmetrization of a probability measure is a probability measure. -/
instance isProbabilityMeasure_symmetrize (μ : Measure G) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.symmetrize := by
  rw [symmetrize_def]
  infer_instance

/-- The symmetrization of the zero measure is the zero measure. -/
@[simp, grind =]
theorem symmetrize_zero : (0 : Measure G).symmetrize = 0 := by
  simp [symmetrize_def]

end SymmetrizeMonoid

/-- Symmetrizing any Dirac point mass on a measurable additive group yields `Measure.dirac 0`. -/
@[simp, grind =]
theorem symmetrize_dirac {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] (a : G) :
    (Measure.dirac a).symmetrize = Measure.dirac 0 := by
  rw [symmetrize_def, Measure.map_dirac' measurable_neg, Measure.dirac_conv_dirac, add_neg_cancel]

end Measure

/-! ### Translation reduction and finite-horizon sinc representation -/

/-- Translating a Borel measure `μ` on `ℝ` by `-x₀` multiplies its characteristic function at `t`
by `exp (-(t * x₀ * I))`. -/
theorem charFun_map_sub_const (μ : Measure ℝ) (x₀ t : ℝ) :
    charFun (μ.map (· - x₀)) t = Complex.exp (-(t * x₀ * Complex.I)) * charFun μ t := by
  have hfun : (fun x : ℝ ↦ x - x₀) = (· + (-x₀)) := by
    ext x
    exact sub_eq_add_neg x x₀
  rw [hfun, charFun_map_add_const, mul_comm]
  congr 2
  simp [mul_comm]

/-- Modulated Cesàro averaging at `x₀` reduces to unmodulated Cesàro averaging of the translated
measure `μ.map (· - x₀)` at `0`. -/
theorem charFunCesaroAvg_eq_map_sub (μ : Measure ℝ) (x₀ T : ℝ) :
    charFunCesaroAvg μ x₀ T = charFunCesaroAvg (μ.map (· - x₀)) 0 T := by
  rw [charFunCesaroAvg_def, charFunCesaroAvg_zero_left]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [charFun_map_sub_const]

private lemma integrable_sinc_mul_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (T x₀ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sinc (T * (x - x₀))) μ := by
  refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ)) (integrable_const 1)
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_sinc_le_one (T * (x - x₀))

/-- For any finite Borel measure `μ` on `ℝ` and `0 < T`, the modulated Cesàro frequency average
equals the spatial integral of the dilated sinc kernel `x ↦ Real.sinc (T * (x - x₀))`. -/
theorem charFunCesaroAvg_eq_integral_sinc (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    charFunCesaroAvg μ x₀ T = ((∫ x : ℝ, Real.sinc (T * (x - x₀)) ∂μ : ℝ) : ℂ) := by
  have h2T : ((2 * T : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos hT).ne'
  rw [charFunCesaroAvg_eq_map_sub, charFunCesaroAvg_zero_left, integral_charFun_Icc hT]
  have hmap : ∫ y : ℝ, Real.sinc (T * y) ∂(μ.map (· - x₀)) =
      ∫ x : ℝ, Real.sinc (T * (x - x₀)) ∂μ :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hmap]
  push_cast at h2T ⊢
  rw [← mul_assoc, inv_mul_cancel₀ h2T, one_mul]

/-- Real part of `charFunCesaroAvg` for a finite Borel measure on `ℝ` and `0 < T`. -/
theorem charFunCesaroAvg_re (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    (charFunCesaroAvg μ x₀ T).re = ∫ x : ℝ, Real.sinc (T * (x - x₀)) ∂μ := by
  rw [charFunCesaroAvg_eq_integral_sinc μ x₀ hT, Complex.ofReal_re]

/-- For any finite Borel measure `μ` on `ℝ`, `charFunCesaroAvg μ x₀ T` has zero imaginary part for
all `x₀, T : ℝ`. -/
@[simp, grind =]
theorem charFunCesaroAvg_im (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ T : ℝ) :
    (charFunCesaroAvg μ x₀ T).im = 0 := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [← charFunCesaroAvg_neg_right μ x₀ T,
      charFunCesaroAvg_eq_integral_sinc μ x₀ (neg_pos.mpr hT), Complex.ofReal_im]
  · simp
  · rw [charFunCesaroAvg_eq_integral_sinc μ x₀ hT, Complex.ofReal_im]

/-- Uniform total-mass bound `‖charFunCesaroAvg μ x₀ T‖ ≤ μ.real Set.univ` for any finite Borel
measure `μ` on `ℝ` and all `x₀, T : ℝ`. -/
theorem norm_charFunCesaroAvg_le (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ T : ℝ) :
    ‖charFunCesaroAvg μ x₀ T‖ ≤ μ.real Set.univ := by
  have hpos : ∀ {S : ℝ}, 0 < S → ‖charFunCesaroAvg μ x₀ S‖ ≤ μ.real Set.univ := by
    intro S hS
    rw [charFunCesaroAvg_eq_integral_sinc μ x₀ hS, Complex.norm_real]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (integrable_sinc_mul_sub μ S x₀).norm (integrable_const (1 : ℝ))
      fun x ↦ ?_).trans (by simp)
    rw [Real.norm_eq_abs]
    exact Real.abs_sinc_le_one (S * (x - x₀))
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [← charFunCesaroAvg_neg_right μ x₀ T]
    exact hpos (neg_pos.mpr hT)
  · simp [measureReal_nonneg]
  · exact hpos hT

/-- Exact evaluation of `charFunCesaroAvg` on a Dirac point mass `Measure.dirac a` for `0 < T`. -/
theorem charFunCesaroAvg_dirac (a x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    charFunCesaroAvg (Measure.dirac a) x₀ T = (Real.sinc (T * (a - x₀)) : ℂ) := by
  rw [charFunCesaroAvg_eq_integral_sinc (Measure.dirac a) x₀ hT, integral_dirac]

/-! ### Paul Lévy's point-mass recovery formula and hyperplane slices -/

private lemma abs_sinc_le_inv_abs {u : ℝ} (hu : u ≠ 0) : |Real.sinc u| ≤ |u|⁻¹ := by
  rw [Real.sinc_of_ne_zero hu, abs_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (abs_nonneg u)

private lemma tendsto_sinc_mul_sub_atTop (x x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.sinc (T * (x - x₀))) atTop
      (𝓝 (({x₀} : Set ℝ).indicator (1 : ℝ → ℝ) x)) := by
  by_cases hx : x = x₀
  · subst hx
    simp only [sub_self, mul_zero, Real.sinc_zero, mem_singleton_iff, indicator_of_mem,
      Pi.one_apply]
    exact tendsto_const_nhds
  · simp only [mem_singleton_iff, hx, not_false_eq_true, indicator_of_notMem]
    have hlim : Tendsto (fun T : ℝ ↦ |x - x₀|⁻¹ * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul |x - x₀|⁻¹
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hne : T * (x - x₀) ≠ 0 := mul_ne_zero hT.ne' (sub_ne_zero.mpr hx)
    rw [Real.norm_eq_abs]
    refine (abs_sinc_le_inv_abs hne).trans_eq ?_
    rw [abs_mul, abs_of_pos hT, mul_inv_rev]

/-- Spatial sinc integral form of Paul Lévy's point-mass formula: for any finite Borel measure `μ`
on `ℝ` and `x₀ : ℝ`, `∫ x, Real.sinc (T * (x - x₀)) ∂μ → μ.real {x₀}` as `T → ∞`. -/
theorem tendsto_integral_sinc_mul_sub_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ x : ℝ, Real.sinc (T * (x - x₀)) ∂μ) atTop (𝓝 (μ.real {x₀})) := by
  have hdom : Tendsto (fun T : ℝ ↦ ∫ x : ℝ, Real.sinc (T * (x - x₀)) ∂μ) atTop
      (𝓝 (∫ x : ℝ, ({x₀} : Set ℝ).indicator (1 : ℝ → ℝ) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun T ↦ by fun_prop)
      (Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ ?_)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun x ↦ tendsto_sinc_mul_sub_atTop x x₀)
    rw [Real.norm_eq_abs]
    exact Real.abs_sinc_le_one (T * (x - x₀))
  rwa [integral_indicator_one (measurableSet_singleton x₀)] at hdom

/-- **Paul Lévy's point-mass recovery formula** on `ℝ`: for any finite Borel measure `μ` on `ℝ` and
spatial point `x₀ : ℝ`, `charFunCesaroAvg μ x₀ T` converges to `(μ.real {x₀} : ℂ)` as `T → ∞`. -/
theorem tendsto_charFunCesaroAvg_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ charFunCesaroAvg μ x₀ T) atTop (𝓝 ((μ.real {x₀} : ℝ) : ℂ)) := by
  have hreal := (Complex.continuous_ofReal.tendsto (μ.real {x₀})).comp
    (tendsto_integral_sinc_mul_sub_atTop μ x₀)
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (charFunCesaroAvg_eq_integral_sinc μ x₀ hT).symm

/-- Real-part form of Paul Lévy's point-mass recovery formula on `ℝ`: for any finite Borel measure
`μ` on `ℝ` and `x₀ : ℝ`, `(charFunCesaroAvg μ x₀ T).re → μ.real {x₀}` as `T → ∞`. -/
theorem tendsto_charFunCesaroAvg_re_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] (x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ (charFunCesaroAvg μ x₀ T).re) atTop (𝓝 (μ.real {x₀})) := by
  have h := (Complex.continuous_re.tendsto ((μ.real {x₀} : ℝ) : ℂ)).comp
    (tendsto_charFunCesaroAvg_atTop μ x₀)
  rw [Complex.ofReal_re] at h
  exact h.congr fun _ ↦ rfl

section HyperplaneSlice

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma charFun_map_inner (μ : Measure E) (v : E) (t : ℝ) :
    charFun (μ.map (fun x : E ↦ inner ℝ x v)) t = charFun μ (t • v) := by
  have hm : Measurable (fun x : E ↦ inner ℝ x v) :=
    (continuous_id.inner continuous_const).measurable
  rw [charFun_apply_real, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, Complex.ofReal_mul]

/-- **Inner-product hyperplane slice formula**: for any finite measure `μ` on a real inner-product
space `E` in which open sets are measurable, any direction `v : E`, and any scalar level `c : ℝ`,
the modulated Cesàro frequency average along the ray `t • v` converges to the hyperplane mass
`(μ.real {x : E | inner ℝ x v = c} : ℂ)` as `T → ∞`. -/
theorem tendsto_cesaro_charFun_smul_atTop (μ : Measure E) [IsFiniteMeasure μ] (v : E) (c : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, Complex.exp (-(t * c * Complex.I)) * charFun μ (t • v))
      atTop (𝓝 ((μ.real {x : E | inner ℝ x v = c} : ℝ) : ℂ)) := by
  let ℓ : E → ℝ := fun x ↦ inner ℝ x v
  have hℓ : Measurable ℓ := (continuous_id.inner continuous_const).measurable
  have hmass : (μ.map ℓ).real {c} = μ.real {x : E | inner ℝ x v = c} := by
    rw [map_measureReal_apply hℓ (measurableSet_singleton c)]
    rfl
  have hlim := tendsto_charFunCesaroAvg_atTop (μ.map ℓ) c
  rw [hmass] at hlim
  refine hlim.congr fun T ↦ ?_
  rw [charFunCesaroAvg_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [charFun_map_inner]

/-- Real-part form of the inner-product hyperplane slice formula. -/
theorem tendsto_cesaro_charFun_smul_re_atTop (μ : Measure E) [IsFiniteMeasure μ] (v : E) (c : ℝ) :
    Tendsto (fun T : ℝ ↦ (((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, Complex.exp (-(t * c * Complex.I)) * charFun μ (t • v)).re)
      atTop (𝓝 (μ.real {x : E | inner ℝ x v = c})) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_cesaro_charFun_smul_atTop μ v c)
  rw [Complex.ofReal_re] at h
  exact h.congr fun _ ↦ rfl

end HyperplaneSlice

/-! ### Characteristic function and origin point mass of the symmetrized measure -/

/-- Reflecting a measure `μ` under negation conjugates its characteristic function on any Borel real
inner-product space. -/
theorem charFun_map_neg {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (t : E) :
    charFun (μ.map Neg.neg) t = conj (charFun μ t) := by
  have hsmul : (Neg.neg : E → E) = ((-1 : ℝ) • ·) := by
    ext x
    simp
  rw [hsmul, charFun_map_smul, neg_one_smul, charFun_neg]

section SymmetrizeCharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- On a second-countable Borel real inner-product space, the characteristic function of
`μ.symmetrize` equals `charFun μ t * conj (charFun μ t)`. -/
theorem charFun_symmetrize_eq_mul_conj (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    charFun μ.symmetrize t = charFun μ t * conj (charFun μ t) := by
  rw [Measure.symmetrize_def, charFun_conv, charFun_map_neg]

/-- On a second-countable Borel real inner-product space, the characteristic function of
`μ.symmetrize` equals `((‖charFun μ t‖ ^ 2 : ℝ) : ℂ)`. -/
@[simp, grind =]
theorem charFun_symmetrize (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    charFun μ.symmetrize t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  rw [charFun_symmetrize_eq_mul_conj, Complex.mul_conj', Complex.ofReal_pow]

end SymmetrizeCharFun

section SingletonSquareSum

private lemma sum_measureReal_singleton_sq_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (s : Finset X) :
    ∑ x ∈ s, (μ.real {x}) ^ 2 ≤ (μ.real Set.univ) ^ 2 := by
  have hdisj : (s : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
  have hsum_le : ∑ x ∈ s, μ.real {x} ≤ μ.real Set.univ := by
    rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
    exact measureReal_mono (subset_univ _)
  calc
    ∑ x ∈ s, (μ.real {x}) ^ 2
      ≤ ∑ x ∈ s, μ.real Set.univ * μ.real {x} := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg
    _ = μ.real Set.univ * ∑ x ∈ s, μ.real {x} := (Finset.mul_sum s _ _).symm
    _ ≤ μ.real Set.univ * μ.real Set.univ :=
        mul_le_mul_of_nonneg_left hsum_le measureReal_nonneg
    _ = (μ.real Set.univ) ^ 2 := (sq _).symm

/-- For any finite Borel measure `μ` on `ℝ`, `x ↦ (μ.real {x}) ^ 2` is summable. -/
theorem summable_measureReal_singleton_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Summable (fun x : ℝ ↦ (μ.real {x}) ^ 2) :=
  summable_of_sum_le (fun x ↦ sq_nonneg (μ.real {x})) (sum_measureReal_singleton_sq_le μ)

/-- For any finite Borel measure `μ` on `ℝ`, `∑' x, (μ.real {x}) ^ 2 ≤ (μ.real Set.univ) ^ 2`. -/
theorem tsum_measureReal_singleton_sq_le (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∑' x : ℝ, (μ.real {x}) ^ 2 ≤ (μ.real Set.univ) ^ 2 :=
  (summable_measureReal_singleton_sq μ).tsum_le_of_sum_le (sum_measureReal_singleton_sq_le μ)

/-- Extended-nonnegative-real origin point mass of the symmetrized measure `μ.symmetrize` on `ℝ`:
`μ.symmetrize {0} = ∑' x, (μ {x}) ^ 2`. -/
theorem symmetrize_apply_zero_eq_tsum_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.symmetrize {0} = ∑' x : ℝ, (μ {x}) ^ 2 := by
  have hs0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hind : Measurable (({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hs0
  have hmeas_sing : Measurable (fun x : ℝ ↦ μ {x}) := by
    have hprod : Measurable (fun p : ℝ × ℝ ↦ ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (p.1 - p.2)) :=
      hind.comp (measurable_fst.sub measurable_snd)
    have hfun : (fun x : ℝ ↦ μ {x}) =
        fun x : ℝ ↦ ∫⁻ y, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x - y) ∂μ := by
      ext x
      have heq : (fun y : ℝ ↦ ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x - y)) =
          ({x} : Set ℝ).indicator 1 := by
        ext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
      rw [heq, lintegral_indicator_one (measurableSet_singleton x)]
    rw [hfun]
    exact hprod.lintegral_prod_right'
  have hdiag : μ.symmetrize {0} = ∫⁻ x, μ {x} ∂μ := by
    rw [Measure.symmetrize_def, ← lintegral_indicator_one hs0, Measure.lintegral_conv hind]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_map (f := fun y : ℝ ↦ ({0} : Set ℝ).indicator 1 (x + y))
      (hind.comp (measurable_const_add x)) measurable_neg]
    have heq : (fun y : ℝ ↦ ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x + -y)) =
        ({x} : Set ℝ).indicator 1 := by
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · have hne : x + -y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [hy, hne]
    rw [heq, lintegral_indicator_one (measurableSet_singleton x)]
  have hdecomp : ∫⁻ x, μ {x} ∂μ = ∫⁻ x, μ {x} ∂(μ.atomicPart + μ.diffusePart) := by
    congr 1
    exact (Measure.atomicPart_add_diffusePart μ).symm
  rw [hdiag, hdecomp, lintegral_add_measure]
  have hdiff : ∫⁻ x, μ {x} ∂μ.diffusePart = 0 := by
    have hae : ∀ᵐ x ∂μ.diffusePart, x ∉ μ.positiveSingletons := by
      rw [ae_iff]
      simp only [Classical.not_not]
      exact TauCeti.diffusePart_apply_positiveSingletons
    refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
    simpa [Measure.mem_positiveSingletons_iff] using hx
  rw [hdiff, add_zero, Measure.atomicPart_eq_sum_dirac μ, lintegral_sum_measure]
  have hsum : (∑' a : μ.positiveSingletons,
      ∫⁻ x, μ {x} ∂(μ {(a : ℝ)} • Measure.dirac (a : ℝ))) =
      ∑' a : μ.positiveSingletons, (μ {(a : ℝ)}) ^ 2 := by
    refine tsum_congr fun a ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_sing, sq, smul_eq_mul]
  rw [hsum, tsum_subtype μ.positiveSingletons (fun x : ℝ ↦ (μ {x}) ^ 2)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ μ.positiveSingletons
  · simp [hx]
  · have hx0 : μ {x} = 0 := by simpa [Measure.mem_positiveSingletons_iff] using hx
    simp [hx, hx0]

/-- For any finite Borel measure `μ` on `ℝ`, the real origin point mass of `μ.symmetrize` equals the
diagonal sum of squared singleton masses `∑' x, (μ.real {x}) ^ 2`. -/
theorem symmetrize_measureReal_singleton_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.symmetrize.real {0} = ∑' x : ℝ, (μ.real {x}) ^ 2 := by
  have hsum := summable_measureReal_singleton_sq μ
  have hofReal : ENNReal.ofReal (∑' x : ℝ, (μ.real {x}) ^ 2) = ∑' x : ℝ, (μ {x}) ^ 2 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ sq_nonneg (μ.real {x})) hsum]
    refine tsum_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ {x})]
  rw [measureReal_def, symmetrize_apply_zero_eq_tsum_sq μ, ← hofReal,
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ sq_nonneg (μ.real {x}))]

end SingletonSquareSum

/-! ### Wiener's quadratic frequency-average theorem and atomlessness criteria -/

/-- **Wiener's atomic mass theorem**: for any finite Borel measure `μ` on `ℝ`, the quadratic Cesàro
frequency average `(2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2` converges as `T → ∞` to the sum of
squared singleton masses `∑' x, (μ.real {x}) ^ 2`. -/
theorem tendsto_cesaro_norm_charFun_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2)
      atTop (𝓝 (∑' x : ℝ, (μ.real {x}) ^ 2)) := by
  have hlim := tendsto_charFunCesaroAvg_re_atTop μ.symmetrize 0
  rw [symmetrize_measureReal_singleton_zero μ] at hlim
  refine hlim.congr fun T ↦ ?_
  rw [charFunCesaroAvg_zero_left]
  simp_rw [charFun_symmetrize μ]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Explicit singleton-zero form of Wiener's atomlessness criterion: a finite Borel measure `μ` on
`ℝ` assigns zero mass to every singleton if and only if its quadratic Cesàro frequency average
converges to `0` as `T → ∞`. -/
theorem forall_measure_singleton_eq_zero_iff_tendsto_cesaro_norm_charFun_sq (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (∀ x : ℝ, μ {x} = 0) ↔
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2) atTop (𝓝 0) := by
  have hw := tendsto_cesaro_norm_charFun_sq μ
  have hsum := summable_measureReal_singleton_sq μ
  constructor
  · intro hzero
    have htsum : ∑' x : ℝ, (μ.real {x}) ^ 2 = 0 := by
      have hterm : ∀ x : ℝ, (μ.real {x}) ^ 2 = 0 := fun x ↦ by
        simp [measureReal_def, hzero x]
      simp [hterm]
    rwa [htsum] at hw
  · intro hlim
    have htsum : ∑' x : ℝ, (μ.real {x}) ^ 2 = 0 := tendsto_nhds_unique hw hlim
    intro x
    have hx_le : (μ.real {x}) ^ 2 ≤ ∑' y : ℝ, (μ.real {y}) ^ 2 := by
      simpa using hsum.sum_le_tsum ({x} : Finset ℝ) (fun y _ ↦ sq_nonneg (μ.real {y}))
    have hx_sq : (μ.real {x}) ^ 2 = 0 :=
      le_antisymm (hx_le.trans_eq htsum) (sq_nonneg (μ.real {x}))
    exact (measureReal_eq_zero_iff (μ := μ)).mp (sq_eq_zero_iff.mp hx_sq)

/-- **Wiener's atomlessness criterion**: a finite Borel measure `μ` on `ℝ` satisfies
`NullSingletonClass μ` if and only if `(2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2 → 0` as
`T → ∞`. -/
theorem nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    NullSingletonClass μ ↔
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2) atTop (𝓝 0) := by
  rw [← forall_measure_singleton_eq_zero_iff_tendsto_cesaro_norm_charFun_sq μ]
  exact ⟨fun h ↦ h.measure_singleton, fun h ↦ ⟨h⟩⟩

private lemma intervalIntegrable_norm_charFun_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖charFun μ t‖ ^ 2) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ (μ.real Set.univ) ^ 2) (by simp)
    (stronglyMeasurable_charFun.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le t) 2

/-- If `charFun μ` vanishes along `cocompact ℝ`, then the quadratic Cesàro frequency average of `μ`
converges to `0` as `T → ∞`. -/
theorem tendsto_cesaro_norm_charFun_sq_zero_of_tendsto_cocompact (μ : Measure ℝ)
    [IsFiniteMeasure μ] (h : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2) atTop (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at h
  have hsq_top : Tendsto (fun t : ℝ ↦ ‖charFun μ t‖ ^ 2) atTop (𝓝 0) := by
    have hpow := h.2.norm.pow 2
    rwa [norm_zero, zero_pow two_ne_zero] at hpow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hsq_top) (ε / 2) (half_pos hε)
  let R : ℝ := max 1 R₁
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htail_top : ∀ t : ℝ, R ≤ t → ‖charFun μ t‖ ^ 2 ≤ ε / 2 := by
    intro t ht
    have hd := hR₁ t (le_trans (le_max_right 1 R₁) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
    exact hd.le
  have htail_bot : ∀ t : ℝ, t ≤ -R → ‖charFun μ t‖ ^ 2 ≤ ε / 2 := by
    intro t ht
    have hneg : ‖charFun μ t‖ ^ 2 = ‖charFun μ (-t)‖ ^ 2 := by
      rw [charFun_neg, Complex.norm_conj]
    rw [hneg]
    exact htail_top (-t) (by linarith)
  let M : ℝ := (μ.real Set.univ) ^ 2
  refine ⟨max R (2 * R * M / ε + 1), fun T hT ↦ ?_⟩
  have hR_le_T : R ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le hR_pos hR_le_T
  have hT_large : 2 * R * M / ε < T := by
    have hle : 2 * R * M / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
    linarith
  have hnonneg : 0 ≤ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_norm_charFun_sq μ (-T) (-R))
    (intervalIntegrable_norm_charFun_sq μ (-R) T)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_norm_charFun_sq μ (-R) R)
    (intervalIntegrable_norm_charFun_sq μ R T)
  have hleft : ∫ t in -T..-R, ‖charFun μ t‖ ^ 2 ≤ (T - R) * (ε / 2) := by
    have hmono := intervalIntegral.integral_mono_on (a := -T) (b := -R) (by linarith)
      (intervalIntegrable_norm_charFun_sq μ (-T) (-R)) intervalIntegrable_const
      fun t ht ↦ htail_bot t ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hmid : ∫ t in -R..R, ‖charFun μ t‖ ^ 2 ≤ 2 * R * M := by
    have hmono := intervalIntegral.integral_mono_on (a := -R) (b := R) (by linarith)
      (intervalIntegrable_norm_charFun_sq μ (-R) R) intervalIntegrable_const
      fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le t) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hright : ∫ t in R..T, ‖charFun μ t‖ ^ 2 ≤ (T - R) * (ε / 2) := by
    have hmono := intervalIntegral.integral_mono_on (a := R) (b := T) hR_le_T
      (intervalIntegrable_norm_charFun_sq μ R T) intervalIntegrable_const
      fun t ht ↦ htail_top t ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have htot : ∫ t in -T..T, ‖charFun μ t‖ ^ 2 ≤ 2 * R * M + (T - R) * ε := by
    rw [← hsplit1, ← hsplit2]
    linarith
  have hmid_div : (2 * T)⁻¹ * (2 * R * M) < ε / 2 := by
    have hmul : 2 * R * M < T * ε := (div_lt_iff₀ hε).mp hT_large
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have htail_div : (2 * T)⁻¹ * ((T - R) * ε) ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  calc
    (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2
      ≤ (2 * T)⁻¹ * (2 * R * M + (T - R) * ε) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (by positivity))
    _ = (2 * T)⁻¹ * (2 * R * M) + (2 * T)⁻¹ * ((T - R) * ε) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hmid_div htail_div
    _ = ε := add_halves ε

/-- **Riemann–Lebesgue atomlessness corollary**: if the characteristic function of a finite Borel
measure `μ` on `ℝ` vanishes along `cocompact ℝ`, then `μ` is atomless (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_tendsto_charFun_cocompact (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)) :
    NullSingletonClass μ :=
  (nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq μ).mpr
    (tendsto_cesaro_norm_charFun_sq_zero_of_tendsto_cocompact μ h)

/-- Two-sided infinity form (`atBot ⊔ atTop`) of the Riemann–Lebesgue atomlessness corollary for a
finite Borel measure `μ` on `ℝ`. -/
theorem nullSingletonClass_of_tendsto_charFun_atBot_atTop (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Tendsto (charFun μ) (atBot ⊔ atTop) (𝓝 0)) :
    NullSingletonClass μ := by
  refine nullSingletonClass_of_tendsto_charFun_cocompact μ ?_
  rwa [cocompact_eq_atBot_atTop]

end MeasureTheory

namespace TauCeti

/-! ### Bochner representing-measure counterparts -/

private lemma cesaro_norm_sq_bochnerMeasure_eq {F : ℝ → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) (T : ℝ) :
    (2 * T)⁻¹ * ∫ v in -T..T, ‖F v‖ ^ 2 =
      (2 * (2 * Real.pi * T))⁻¹ *
        ∫ t in -(2 * Real.pi * T)..(2 * Real.pi * T),
          ‖MeasureTheory.charFun (bochnerMeasure F) t‖ ^ 2 := by
  have hnorm : ∀ v : ℝ,
      ‖F v‖ ^ 2 = ‖MeasureTheory.charFun (bochnerMeasure F) (2 * Real.pi * v)‖ ^ 2 := by
    intro v
    have hrep := (integral_fourierAtom_bochnerMeasure hcont hpd v).symm.trans
      (integral_fourierAtom_eq_charFun_neg_two_pi_smul (μ := bochnerMeasure F) v)
    have hsmul : ((-2 * Real.pi : ℝ) • v) = -(2 * Real.pi * v) := by
      simp [smul_eq_mul, neg_mul]
    rw [hrep, hsmul, MeasureTheory.charFun_neg, Complex.norm_conj]
  simp_rw [hnorm]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ ‖MeasureTheory.charFun (bochnerMeasure F) t‖ ^ 2) hpi, smul_eq_mul, mul_neg]
  ring

/-- **Wiener's atomic mass formula for Bochner representing measures**: if `F : ℝ → ℂ` is
continuous and positive definite with Bochner representing measure `bochnerMeasure F`, then
`(2 * T)⁻¹ * ∫ v in -T..T, ‖F v‖ ^ 2` converges as `T → ∞` to
`∑' x, ((bochnerMeasure F).real {x}) ^ 2`. -/
theorem tendsto_cesaro_norm_sq_bochnerMeasure {F : ℝ → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ v in -T..T, ‖F v‖ ^ 2)
      atTop (𝓝 (∑' x : ℝ, ((bochnerMeasure F).real {x}) ^ 2)) := by
  have hscale : Tendsto (fun T : ℝ ↦ 2 * Real.pi * T) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop (mul_pos two_pos Real.pi_pos)
  have hlim := (MeasureTheory.tendsto_cesaro_norm_charFun_sq (bochnerMeasure F)).comp hscale
  exact hlim.congr fun T ↦ (cesaro_norm_sq_bochnerMeasure_eq hcont hpd T).symm

/-- **Atomlessness criterion for Bochner representing measures**: for a continuous
positive-definite function `F : ℝ → ℂ`, `NullSingletonClass (bochnerMeasure F)` holds if and only
if `(2 * T)⁻¹ * ∫ v in -T..T, ‖F v‖ ^ 2 → 0` as `T → ∞`. -/
theorem nullSingletonClass_bochnerMeasure_iff_tendsto_cesaro_norm_sq {F : ℝ → ℂ}
    (hcont : Continuous F) (hpd : IsPositiveDefiniteSub F) :
    NullSingletonClass (bochnerMeasure F) ↔
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ v in -T..T, ‖F v‖ ^ 2) atTop (𝓝 0) := by
  rw [MeasureTheory.nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq (bochnerMeasure F)]
  constructor
  · intro hlim
    have hscale : Tendsto (fun T : ℝ ↦ 2 * Real.pi * T) atTop atTop :=
      Filter.tendsto_id.const_mul_atTop (mul_pos two_pos Real.pi_pos)
    exact (hlim.comp hscale).congr fun T ↦ (cesaro_norm_sq_bochnerMeasure_eq hcont hpd T).symm
  · intro hlim
    have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hscale : Tendsto (fun S : ℝ ↦ (2 * Real.pi)⁻¹ * S) atTop atTop :=
      Filter.tendsto_id.const_mul_atTop (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
    refine (hlim.comp hscale).congr fun S ↦ ?_
    dsimp only [Function.comp_def]
    have hcancel : 2 * Real.pi * ((2 * Real.pi)⁻¹ * S) = S := mul_inv_cancel_left₀ hpi_ne S
    rw [cesaro_norm_sq_bochnerMeasure_eq hcont hpd ((2 * Real.pi)⁻¹ * S), hcancel]

/-- If a continuous positive-definite function `F : ℝ → ℂ` vanishes along `cocompact ℝ`, then its
Bochner representing measure `bochnerMeasure F` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_bochnerMeasure_of_tendsto_cocompact {F : ℝ → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) (hlim : Tendsto F (cocompact ℝ) (𝓝 0)) :
    NullSingletonClass (bochnerMeasure F) := by
  refine MeasureTheory.nullSingletonClass_of_tendsto_charFun_atBot_atTop (bochnerMeasure F) ?_
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hlim
  rw [tendsto_sup]
  have hchar : ∀ t : ℝ, MeasureTheory.charFun (bochnerMeasure F) t =
      F (-(2 * Real.pi)⁻¹ * t) := by
    intro t
    have hrep := (integral_fourierAtom_bochnerMeasure hcont hpd (-(2 * Real.pi)⁻¹ * t)).symm.trans
      (integral_fourierAtom_eq_charFun_neg_two_pi_smul
        (μ := bochnerMeasure F) (-(2 * Real.pi)⁻¹ * t))
    have hsmul : ((-2 * Real.pi : ℝ) • (-(2 * Real.pi)⁻¹ * t)) = t := by
      simp only [smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [hsmul] at hrep
    exact hrep.symm
  have hfun : MeasureTheory.charFun (bochnerMeasure F) = fun t ↦ F (-(2 * Real.pi)⁻¹ * t) :=
    funext hchar
  rw [hfun]
  have hneg_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hmap_bot : Tendsto (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * t) atBot atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * (-t)) atBot atTop :=
      Filter.tendsto_neg_atBot_atTop.const_mul_atTop hneg_pos
    exact h1.congr fun t ↦ by ring
  have hmap_top : Tendsto (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * t) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ -((2 * Real.pi)⁻¹ * t)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hneg_pos)
    exact h1.congr fun t ↦ by ring
  exact ⟨hlim.2.comp hmap_bot, hlim.1.comp hmap_top⟩

end TauCeti

namespace MeasureTheory

/-! ### Separation witnesses: Dirac point mass versus Gaussian and uniform laws -/

/-- A Dirac point mass `Measure.dirac x₀` on `ℝ` is not atomless (`¬ NullSingletonClass`). -/
theorem not_nullSingletonClass_dirac_wiener_atom (x₀ : ℝ) :
    ¬ NullSingletonClass (Measure.dirac x₀) := by
  intro h
  have h0 : Measure.dirac x₀ {x₀} = 0 := @measure_singleton _ _ (Measure.dirac x₀) h x₀
  rw [Measure.dirac_apply' x₀ (measurableSet_singleton x₀), indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

/-- For any `x₀ : ℝ` and `0 < T`, the quadratic Cesàro frequency average of `Measure.dirac x₀`
equals `1`. -/
theorem cesaro_norm_charFun_sq_dirac (x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun (Measure.dirac x₀) t‖ ^ 2 = 1 := by
  have hnorm : ∀ t : ℝ, ‖charFun (Measure.dirac x₀) t‖ ^ 2 = 1 := fun t ↦ by
    rw [charFun_apply_real, integral_dirac, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, ← two_mul,
    inv_mul_cancel₀ (mul_pos two_pos hT).ne']

/-- For any `x₀ : ℝ`, the quadratic Cesàro frequency average of `Measure.dirac x₀` converges to
`1` as `T → ∞`. -/
theorem tendsto_cesaro_norm_charFun_sq_dirac (x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun (Measure.dirac x₀) t‖ ^ 2)
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (cesaro_norm_charFun_sq_dirac x₀ hT).symm

/-- Non-atomless probability-measure witness on `ℝ` whose quadratic Cesàro frequency average
converges to `1`. -/
theorem exists_probabilityMeasure_not_nullSingletonClass_cesaro_eq_one :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ NullSingletonClass μ ∧
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2) atTop (𝓝 1) :=
  ⟨Measure.dirac 0, inferInstance, not_nullSingletonClass_dirac_wiener_atom 0,
    tendsto_cesaro_norm_charFun_sq_dirac 0⟩

/-- The characteristic function of the standard Gaussian measure `gaussianReal 0 1` on `ℝ` vanishes
along `cocompact ℝ`. -/
theorem tendsto_charFun_gaussianReal_zero_one_cocompact :
    Tendsto (charFun (ProbabilityTheory.gaussianReal 0 1)) (cocompact ℝ) (𝓝 0) := by
  have hnorm : ∀ t : ℝ,
      ‖charFun (ProbabilityTheory.gaussianReal 0 1) t‖ = Real.exp (-(t ^ 2 / 2)) := by
    intro t
    rw [ProbabilityTheory.charFun_gaussianReal]
    have harg : ((t : ℂ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) =
        ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp, Complex.ofReal_re]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [hnorm, cocompact_eq_atBot_atTop]
  have hsq : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) (atBot ⊔ atTop) atBot := by
    rw [tendsto_sup]
    have htop : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) atTop atBot := by
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      exact (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const two_pos
    have hbot : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) atBot atBot := by
      have hev : (fun t : ℝ ↦ -(t ^ 2 / 2)) = (fun t : ℝ ↦ -((-t) ^ 2 / 2)) := by
        ext t
        ring
      rw [hev]
      exact htop.comp Filter.tendsto_neg_atBot_atTop
    exact ⟨hbot, htop⟩
  exact Real.tendsto_exp_atBot.comp hsq

/-- The standard Gaussian measure `gaussianReal 0 1` on `ℝ` is atomless (`NullSingletonClass`),
recovered via the Riemann–Lebesgue atomlessness criterion. -/
theorem nullSingletonClass_gaussianReal_zero_one :
    NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
  nullSingletonClass_of_tendsto_charFun_cocompact _
    tendsto_charFun_gaussianReal_zero_one_cocompact

/-- The quadratic Cesàro frequency average of the standard Gaussian measure `gaussianReal 0 1`
converges to `0` as `T → ∞`. -/
theorem tendsto_cesaro_norm_charFun_sq_gaussianReal_zero_one :
    Tendsto (fun T : ℝ ↦
      (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun (ProbabilityTheory.gaussianReal 0 1) t‖ ^ 2)
      atTop (𝓝 0) :=
  (nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq _).mp
    nullSingletonClass_gaussianReal_zero_one

/-- Restriction of Lebesgue measure on `ℝ` to `Set.Icc 0 1` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Explicit characteristic function of the uniform probability measure `volume.restrict (Icc 0 1)`
on `ℝ`: `charFun (volume.restrict (Icc 0 1)) t = exp ((t / 2) * I) * Real.sinc (t / 2)`. -/
theorem charFun_volume_restrict_Icc_zero_one (t : ℝ) :
    charFun (volume.restrict (Set.Icc (0 : ℝ) 1)) t =
      Complex.exp ((t / 2 : ℝ) * Complex.I) * (Real.sinc (t / 2) : ℂ) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [charFun_apply_real, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases ht : t = 0
  · subst ht
    simp
  · have hshift : ∫ x in (0 : ℝ)..1, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) =
        Complex.exp ((t / 2 : ℝ) * Complex.I) *
          ∫ u in (-2⁻¹ : ℝ)..2⁻¹, Complex.exp ((t * u : ℝ) * Complex.I) := by
      have hcomp := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 1)
        (fun u : ℝ ↦ Complex.exp (((t * u + t / 2 : ℝ) : ℂ) * Complex.I)) (2⁻¹ : ℝ)
      have ha : (0 : ℝ) - 2⁻¹ = -2⁻¹ := zero_sub _
      have hb : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by ring
      rw [ha, hb] at hcomp
      have hlhs : ∫ x in (0 : ℝ)..1,
          Complex.exp (((t * (x - 2⁻¹) + t / 2 : ℝ) : ℂ) * Complex.I) =
          ∫ x in (0 : ℝ)..1, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        congr 1
        push_cast
        ring
      have hrhs : ∫ u in (-2⁻¹ : ℝ)..2⁻¹,
          Complex.exp (((t * u + t / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((t / 2 : ℝ) * Complex.I) *
            ∫ u in (-2⁻¹ : ℝ)..2⁻¹, Complex.exp ((t * u : ℝ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      exact hlhs.symm.trans (hcomp.trans hrhs)
    have hmul : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        (fun x : ℝ ↦ Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)) := by
      ext x
      ring_nf
    rw [hmul, hshift]
    congr 1
    rw [intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ Complex.exp ((s : ℝ) * Complex.I)) ht]
    have hlim1 : t * (-2⁻¹ : ℝ) = -(t / 2) := by ring
    have hlim2 : t * (2⁻¹ : ℝ) = t / 2 := by ring
    rw [hlim1, hlim2, integral_exp_mul_I_eq_sinc (t / 2), Complex.real_smul]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    push_cast
    field_simp [htc]

/-- Modulus of the characteristic function of the uniform probability measure on `[0, 1]`:
`‖charFun (volume.restrict (Icc 0 1)) t‖ = |Real.sinc (t / 2)|`. -/
theorem norm_charFun_volume_restrict_Icc_zero_one (t : ℝ) :
    ‖charFun (volume.restrict (Set.Icc (0 : ℝ) 1)) t‖ = |Real.sinc (t / 2)| := by
  rw [charFun_volume_restrict_Icc_zero_one t, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- The characteristic function of `volume.restrict (Set.Icc 0 1)` vanishes along `cocompact ℝ`. -/
theorem tendsto_charFun_volume_restrict_Icc_zero_one_cocompact :
    Tendsto (charFun (volume.restrict (Set.Icc (0 : ℝ) 1))) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_charFun_volume_restrict_Icc_zero_one, cocompact_eq_atBot_atTop, tendsto_sup]
  have htop : Tendsto (fun t : ℝ ↦ |Real.sinc (t / 2)|) atTop (𝓝 0) := by
    have hbound : Tendsto (fun t : ℝ ↦ 2 * t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    have hne : t / 2 ≠ 0 := div_ne_zero ht.ne' two_ne_zero
    refine (abs_sinc_le_inv_abs hne).trans_eq ?_
    rw [abs_of_pos (half_pos ht)]
    ring
  have hbot : Tendsto (fun t : ℝ ↦ |Real.sinc (t / 2)|) atBot (𝓝 0) := by
    have hev : (fun t : ℝ ↦ |Real.sinc (t / 2)|) = (fun t : ℝ ↦ |Real.sinc ((-t) / 2)|) := by
      ext t
      rw [neg_div, Real.sinc_neg]
    rw [hev]
    exact htop.comp Filter.tendsto_neg_atBot_atTop
  exact ⟨hbot, htop⟩

/-- Restriction of Lebesgue measure on `ℝ` to `Set.Icc 0 1` satisfies `NullSingletonClass`. -/
theorem nullSingletonClass_volume_restrict_Icc_zero_one :
    NullSingletonClass (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have := isProbabilityMeasure_volume_restrict_Icc_zero_one
    infer_instance
  exact nullSingletonClass_of_tendsto_charFun_cocompact _
    tendsto_charFun_volume_restrict_Icc_zero_one_cocompact

/-- The quadratic Cesàro frequency average of `volume.restrict (Set.Icc 0 1)` converges to `0` as
`T → ∞`. -/
theorem tendsto_cesaro_norm_charFun_sq_volume_restrict_Icc_zero_one :
    Tendsto (fun T : ℝ ↦
      (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun (volume.restrict (Set.Icc (0 : ℝ) 1)) t‖ ^ 2)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have := isProbabilityMeasure_volume_restrict_Icc_zero_one
    infer_instance
  exact (nullSingletonClass_iff_tendsto_cesaro_norm_charFun_sq _).mp
    nullSingletonClass_volume_restrict_Icc_zero_one

/-- Atomless continuous probability-measure witness on `ℝ` whose characteristic function vanishes at
infinity and whose quadratic Cesàro frequency average converges to `0`. -/
theorem exists_probabilityMeasure_nullSingletonClass_cesaro_eq_zero :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ ^ 2) atTop (𝓝 0) :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), isProbabilityMeasure_volume_restrict_Icc_zero_one,
    nullSingletonClass_volume_restrict_Icc_zero_one,
    tendsto_charFun_volume_restrict_Icc_zero_one_cocompact,
    tendsto_cesaro_norm_charFun_sq_volume_restrict_Icc_zero_one⟩

end MeasureTheory
