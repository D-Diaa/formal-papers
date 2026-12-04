module

public import PaperLib.Probability.Renewal.IntegratedTail.Basic

/-!
# Integrated-Tail Laplace Transforms and Volterra–Convolution CDF Identity

This module establishes the complex and real Laplace transforms of the integrated-tail equilibrium
law `PaperLib.MeasureTheory.Measure.integratedTailMeasure` and identifies the iterated Volterra
cumulative sequence `PaperLib.MeasureTheory.Measure.iteratedVolterraCum` with the cumulative
distribution functions of convolution powers of `integratedTailMeasure`:

1. **Complex and real Laplace transforms**: integrability of `Complex.exp (-s * x)` and
   `Real.exp (-s * x)` under `μ` and `integratedTailMeasure μ`, density-to-measure transfer,
   exact complex Laplace-tail identity `(1 - ∫ e^{-s x} ∂μ) / s` and integrated-tail Laplace
   formula `(1 - ∫ e^{-s x} ∂μ) / (s * ∫ x ∂μ)` for `0 < s.re`, and their real specializations for
   `0 < s`.
2. **Volterra–convolution CDF identity**: support of all convolution powers of
   `integratedTailMeasure μ` on `[0, ∞)` and the recursive identity
   `iteratedVolterraCum μ n u = ((integratedTailMeasure μ).convolutionPower n).real (Set.Iic u)`
   for all `n : ℕ` and `0 ≤ u`, yielding nonnegativity, upper bound `1`, and monotonicity on
   `[0, ∞)`.

## Main declarations

* `MeasureTheory.Measure.setIntegral_Ioi_cexp_mul_measureReal_Ioi`,
  `MeasureTheory.Measure.integral_cexp_integratedTailMeasure`,
  `MeasureTheory.Measure.setIntegral_Ioi_exp_neg_mul_measureReal_Ioi`,
  `MeasureTheory.Measure.integral_exp_integratedTailMeasure`: complex and real Laplace-tail
  identities and Laplace transforms of the integrated-tail equilibrium law.
* `MeasureTheory.Measure.convolutionPower_integratedTailMeasure_Iio_zero`,
  `MeasureTheory.Measure.iteratedVolterraCum_eq_convolutionPower_real_Iic`,
  `MeasureTheory.Measure.iteratedVolterraCum_nonneg`,
  `MeasureTheory.Measure.iteratedVolterraCum_le_one`,
  `MeasureTheory.Measure.monotoneOn_iteratedVolterraCum`: Volterra–convolution CDF identity and
  basic monotonicity/bound properties.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace MeasureTheory.Measure

open PaperLib.MeasureTheory.Measure

/-! ### Laplace transforms and Volterra–convolution CDF identity -/

section LaplaceAndVolterra

/-- For a finite Borel measure `μ` supported on `[0, ∞)` and `s : ℂ` with `0 ≤ s.re`,
`x ↦ Complex.exp (-s * (x : ℂ))` is `μ`-integrable. -/
theorem integrable_cexp_neg_mul_of_re_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Measurable fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))).aestronglyMeasurable ?_
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hneg
  filter_upwards [hnn] with x hx
  rw [Complex.norm_exp]
  have hre : (-s * (x : ℂ)).re = -s.re * x := by simp
  rw [hre, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx

/-- For a finite Borel measure `μ` with `Integrable (fun x ↦ |x|) μ` and `s : ℂ` with `0 ≤ s.re`,
`x ↦ Complex.exp (-s * (x : ℂ))` is integrable with respect to `integratedTailMeasure μ`. -/
theorem integrable_cexp_neg_mul_integratedTailMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))) (integratedTailMeasure μ) := by
  rw [integrable_integratedTailMeasure_iff]
  refine (integrable_integratedTailDensity hint).mono'
    ((measurable_integratedTailDensity μ).smul
      (by fun_prop : Measurable fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))).aestronglyMeasurable
      ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (integratedTailDensity_nonneg μ x),
    Complex.norm_exp]
  by_cases hx : 0 < x
  · have hre : (-s * (x : ℂ)).re = -s.re * x := by simp
    have hexp : Real.exp ((-s * (x : ℂ)).re) ≤ 1 := by
      rw [hre, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx.le
    exact mul_le_of_le_one_right (integratedTailDensity_nonneg μ x) hexp
  · rw [integratedTailDensity_of_nonpos μ (not_lt.mp hx), zero_mul]

/-- Complex Laplace density-to-measure transfer: when `μ (Set.Iio 0) = 0`, integrating
`Complex.exp (-s * x)` against `integratedTailMeasure μ` over `ℝ` equals the set integral of
`Complex.exp (-s * x) * integratedTailDensity μ x` over `(0, ∞)`. -/
theorem setIntegral_Ioi_cexp_mul_integratedTailDensity {μ : Measure ℝ} (hneg : μ (Set.Iio 0) = 0)
    (s : ℂ) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) * (integratedTailDensity μ x : ℂ) =
      ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) ∂(integratedTailMeasure μ) := by
  have _ := hneg
  rw [integral_integratedTailMeasure_eq_setIntegral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- Complex Laplace-tail identity: for a Borel probability measure `μ` on `ℝ` supported on
`[0, ∞)` (`μ (Set.Iio 0) = 0`) and any `s : ℂ` with `0 < s.re`,
`∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * x) * μ.real (Set.Ioi x) =
  (1 - ∫ y, Complex.exp (-s * y) ∂μ) / s`. -/
theorem setIntegral_Ioi_cexp_mul_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) * (μ.real (Set.Ioi x) : ℂ) =
      (1 - ∫ y : ℝ, Complex.exp (-s * (y : ℂ)) ∂μ) / s := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  set F : ℝ × ℝ → ℂ := T.indicator (fun p ↦ Complex.exp (-s * (p.1 : ℂ))) with hF_def
  have hT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have hF_meas : Measurable F :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-s * (p.1 : ℂ))).indicator hT
  have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s.re * p.1) * (1 : ℝ)) (ν.prod μ) :=
    Integrable.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0) (integrable_const 1)
  have hF_int : Integrable F (ν.prod μ) := by
    refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [hF_def, mul_one]
    by_cases hp : p ∈ T
    · rw [Set.indicator_of_mem hp, Complex.norm_exp]
      have hre : (-s * (p.1 : ℂ)).re = -s.re * p.1 := by simp
      rw [hre]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact Real.exp_nonneg _
  have hleft : ∫ x, (∫ y, F (x, y) ∂μ) ∂ν =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) * (μ.real (Set.Ioi x) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hsec : (fun y : ℝ ↦ F (x, y)) =
        (Set.Ioi x).indicator (fun _ ↦ Complex.exp (-s * (x : ℂ))) := by
      ext y
      by_cases hxy : x < y <;> simp [hF_def, T, hxy]
    rw [hsec, integral_indicator measurableSet_Ioi, setIntegral_const, Complex.real_smul, mul_comm]
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr (fun h0 ↦ hs.ne' (by simp [h0]))
  have hright : ∫ y, (∫ x, F (x, y) ∂ν) ∂μ =
      (1 - ∫ y : ℝ, Complex.exp (-s * (y : ℂ)) ∂μ) / s := by
    have hinner : (fun y : ℝ ↦ ∫ x, F (x, y) ∂ν) =ᵐ[μ]
        fun y : ℝ ↦ (1 - Complex.exp (-s * (y : ℂ))) / s := by
      have hnn : ∀ᵐ y ∂μ, 0 ≤ y := by simpa [ae_iff, Set.Iio_def] using hneg
      filter_upwards [hnn] with y hy
      have hsec : (fun x : ℝ ↦ F (x, y)) =
          (Set.Iio y).indicator (fun x ↦ Complex.exp (-s * (x : ℂ))) := by
        ext x
        by_cases hxy : x < y <;> simp [hF_def, T, hxy]
      have hset : ν.restrict (Set.Iio y) = volume.restrict (Set.Ioo 0 y) := by
        rw [Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
      rw [hsec, integral_indicator measurableSet_Iio, hset, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy, integral_exp_mul_complex hs_ne]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    rw [integral_congr_ae hinner, integral_div,
      integral_sub (integrable_const 1) (integrable_cexp_neg_mul_of_re_nonneg hneg hs.le),
      integral_const, probReal_univ, one_smul]
  rw [← hleft, ← integral_prod F hF_int, integral_prod_symm F hF_int, hright]

/-- Complex Laplace transform of the integrated-tail equilibrium law: for a Borel probability
measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with strictly positive mean
`0 < ∫ x, x ∂μ` and any `s : ℂ` with `0 < s.re`,
`∫ x, Complex.exp (-s * x) ∂(integratedTailMeasure μ) =
  (1 - ∫ x, Complex.exp (-s * x) ∂μ) / (s * ∫ x, x ∂μ)`. -/
theorem integral_cexp_integratedTailMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hpos : 0 < ∫ x, x ∂μ) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) ∂(integratedTailMeasure μ) =
      (1 - ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) ∂μ) / (s * (∫ x : ℝ, x ∂μ : ℝ)) := by
  rw [← setIntegral_Ioi_cexp_mul_integratedTailDensity hneg s]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) *
      (integratedTailDensity μ x : ℂ) =
      (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) * (μ.real (Set.Ioi x) : ℂ)) /
        (∫ y : ℝ, y ∂μ : ℝ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [integratedTailDensity_of_pos hx (measure_lt_top μ _) hpos, Complex.ofReal_div,
      mul_div_assoc]
  rw [hcongr, setIntegral_Ioi_cexp_mul_measureReal_Ioi hneg hs, div_div]

/-- For a finite Borel measure `μ` supported on `[0, ∞)` and real `0 ≤ s`,
`x ↦ Real.exp (-s * x)` is `μ`-integrable. -/
theorem integrable_exp_neg_mul_of_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ := by
  refine (integrable_cexp_neg_mul_of_re_nonneg (μ := μ) (s := (s : ℂ)) hneg
    (by simpa using hs)).re.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show -(s : ℂ) * (x : ℂ) = ((-s * x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, RCLike.re_to_complex, Complex.ofReal_re]

/-- For a finite Borel measure `μ` with `Integrable (fun x ↦ |x|) μ` and real `0 ≤ s`,
`x ↦ Real.exp (-s * x)` is integrable with respect to `integratedTailMeasure μ`. -/
theorem integrable_exp_neg_mul_integratedTailMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (integratedTailMeasure μ) := by
  refine (integrable_cexp_neg_mul_integratedTailMeasure (μ := μ) (s := (s : ℂ)) hint
    (by simpa using hs)).re.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show -(s : ℂ) * (x : ℂ) = ((-s * x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, RCLike.re_to_complex, Complex.ofReal_re]

/-- Real Laplace density-to-measure transfer: when `μ (Set.Iio 0) = 0`, integrating
`Real.exp (-s * x)` against `integratedTailMeasure μ` over `ℝ` equals the set integral of
`Real.exp (-s * x) * integratedTailDensity μ x` over `(0, ∞)`. -/
theorem setIntegral_Ioi_exp_mul_integratedTailDensity {μ : Measure ℝ} (hneg : μ (Set.Iio 0) = 0)
    (s : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * integratedTailDensity μ x =
      ∫ x : ℝ, Real.exp (-s * x) ∂(integratedTailMeasure μ) := by
  have _ := hneg
  rw [integral_integratedTailMeasure_eq_setIntegral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Real Laplace-tail identity: for a Borel probability measure `μ` on `ℝ` supported on `[0, ∞)`
(`μ (Set.Iio 0) = 0`) and any real `0 < s`,
`∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x) =
  (1 - ∫ x, Real.exp (-s * x) ∂μ) / s`. -/
theorem setIntegral_Ioi_exp_neg_mul_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x) =
      (1 - ∫ x, Real.exp (-s * x) ∂μ) / s := by
  have hc := congrArg Complex.re
    (setIntegral_Ioi_cexp_mul_measureReal_Ioi (μ := μ) hneg (s := (s : ℂ)) (by simpa using hs))
  have hlhs :
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (x : ℂ)) * (μ.real (Set.Ioi x) : ℂ) =
        ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    rfl
  have hrhs : ∫ y : ℝ, Complex.exp (-(s : ℂ) * (y : ℂ)) ∂μ =
      ((∫ y : ℝ, Real.exp (-s * y) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hlhs, hrhs, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.ofReal_re, Complex.ofReal_re] at hc
  exact hc

/-- Real Laplace transform of the integrated-tail equilibrium law: for a Borel probability measure
`μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with strictly positive mean
`0 < ∫ x, x ∂μ` and any real `0 < s`,
`∫ x, Real.exp (-s * x) ∂(integratedTailMeasure μ) =
  (1 - ∫ x, Real.exp (-s * x) ∂μ) / (s * ∫ x, x ∂μ)`. -/
theorem integral_exp_integratedTailMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hpos : 0 < ∫ x, x ∂μ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Real.exp (-s * x) ∂(integratedTailMeasure μ) =
      (1 - ∫ x : ℝ, Real.exp (-s * x) ∂μ) / (s * ∫ x : ℝ, x ∂μ) := by
  rw [← setIntegral_Ioi_exp_mul_integratedTailDensity hneg s]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * integratedTailDensity μ x =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x)) / (∫ y : ℝ, y ∂μ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [integratedTailDensity_of_pos hx (measure_lt_top μ _) hpos, mul_div_assoc]
  rw [hcongr, setIntegral_Ioi_exp_neg_mul_measureReal_Ioi hneg hs, div_div]

/-- Every convolution power of `integratedTailMeasure μ` assigns zero mass to `(-∞, 0)`. -/
theorem convolutionPower_integratedTailMeasure_Iio_zero (μ : Measure ℝ) :
    ∀ n : ℕ, ((integratedTailMeasure μ).convolutionPower n) (Set.Iio 0) = 0
  | 0 => by simp
  | n + 1 => by
      set ν : Measure ℝ := integratedTailMeasure μ
      have ih := convolutionPower_integratedTailMeasure_Iio_zero μ n
      have hν : ν (Set.Iio 0) = 0 :=
        measure_mono_null Set.Iio_subset_Iic_self (integratedTailMeasure_Iic_zero μ)
      have hm_ind : Measurable ((Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator measurableSet_Iio
      rw [← lintegral_indicator_one measurableSet_Iio,
        lintegral_convolutionPower_succ ν n _ hm_ind]
      refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
      have hnn_ih : ∀ᵐ x ∂ν.convolutionPower n, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using ih
      filter_upwards [hnn_ih] with x hx
      refine (lintegral_eq_zero_iff (hm_ind.comp (measurable_const_add x))).mpr ?_
      have hnn_ν : ∀ᵐ y ∂ν, 0 ≤ y := by simpa [ae_iff, Set.Iio_def] using hν
      filter_upwards [hnn_ν] with y hy
      have hsum : ¬ x + y < 0 := not_lt.mpr (add_nonneg hx hy)
      simp [hsum]

/-- Volterra–convolution cumulative distribution identity: for any finite Borel measure `μ` on `ℝ`
with `μ (Set.Iio 0) = 0`, finite first moment `Integrable (fun x ↦ |x|) μ`, and strictly positive
mean `0 < ∫ x, x ∂μ`, the iterated Volterra cumulative sequence satisfies
`iteratedVolterraCum μ n u = ((integratedTailMeasure μ).convolutionPower n).real (Set.Iic u)` for
all `n : ℕ` and `0 ≤ u`. -/
theorem iteratedVolterraCum_eq_convolutionPower_real_Iic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedVolterraCum μ n u =
      ((integratedTailMeasure μ).convolutionPower n).real (Set.Iic u) := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  induction n generalizing u with
  | zero =>
      rw [iteratedVolterraCum_zero_of_nonneg μ hu, convolutionPower_zero, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem hu, Pi.one_apply,
        ENNReal.toReal_one]
  | succ n ih =>
      set ν : Measure ℝ := integratedTailMeasure μ
      have hm_ind : Measurable ((Set.Iic u).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator measurableSet_Iic
      have hconv_Iic : ν.convolutionPower (n + 1) (Set.Iic u) =
          ∫⁻ s, ν.convolutionPower n (Set.Iic (u - s)) ∂ν := by
        rw [convolutionPower_succ', ← lintegral_indicator_one measurableSet_Iic,
          lintegral_conv hm_ind]
        refine lintegral_congr fun s ↦ ?_
        have hshift : (fun x : ℝ ↦ (Set.Iic u).indicator (1 : ℝ → ℝ≥0∞) (s + x)) =
            (Set.Iic (u - s)).indicator 1 := by
          ext x
          by_cases hx : x ≤ u - s
          · have hsx : s + x ≤ u := by linarith
            simp [hx, hsx]
          · have hsx : ¬ s + x ≤ u := by linarith
            simp [hx, hsx]
        rw [hshift, lintegral_indicator_one measurableSet_Iic]
      have hm_cdf : Measurable fun s : ℝ ↦ ν.convolutionPower n (Set.Iic (u - s)) :=
        Antitone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.mpr (sub_le_sub_left h u))
      have hreal_Iic : (ν.convolutionPower (n + 1)).real (Set.Iic u) =
          ∫ s, (ν.convolutionPower n).real (Set.Iic (u - s)) ∂ν := by
        rw [measureReal_def, hconv_Iic,
          ← integral_toReal hm_cdf.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
        rfl
      rw [hreal_Iic, integral_integratedTailMeasure_eq, iteratedVolterraCum_succ,
        ← integral_indicator measurableSet_Ioc]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioc 0 u
      · rw [Set.indicator_of_mem hs, ih (sub_nonneg.mpr hs.2), smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hs]
        by_cases hs0 : s ≤ 0
        · rw [integratedTailDensity_of_nonpos μ hs0, zero_smul]
        · have hspos : 0 < s := not_le.mp hs0
          have hus : u < s := not_le.mp fun hsu ↦ hs ⟨hspos, hsu⟩
          have hsub_neg : Set.Iic (u - s) ⊆ Set.Iio 0 := fun z hz ↦
            hz.trans_lt (sub_neg.mpr hus)
          have hmeas0 : ν.convolutionPower n (Set.Iic (u - s)) = 0 :=
            measure_mono_null hsub_neg (convolutionPower_integratedTailMeasure_Iio_zero μ n)
          rw [measureReal_def, hmeas0, ENNReal.toReal_zero, smul_zero]

/-- Under equilibrium normalization, `iteratedVolterraCum μ n u` is nonnegative for all `n : ℕ`
and `0 ≤ u`. -/
theorem iteratedVolterraCum_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ iteratedVolterraCum μ n u := by
  rw [iteratedVolterraCum_eq_convolutionPower_real_Iic hneg hint hpos n hu]
  exact measureReal_nonneg

/-- Under equilibrium normalization, `iteratedVolterraCum μ n u ≤ 1` for all `n : ℕ` and
`0 ≤ u`. -/
theorem iteratedVolterraCum_le_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedVolterraCum μ n u ≤ 1 := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  rw [iteratedVolterraCum_eq_convolutionPower_real_Iic hneg hint hpos n hu]
  exact measureReal_le_one

/-- Under equilibrium normalization, `iteratedVolterraCum μ n` is monotone non-decreasing on
`[0, ∞)`. -/
theorem monotoneOn_iteratedVolterraCum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    (n : ℕ) :
    MonotoneOn (iteratedVolterraCum μ n) (Set.Ici 0) := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  intro u hu v hv huv
  rw [iteratedVolterraCum_eq_convolutionPower_real_Iic hneg hint hpos n hu,
    iteratedVolterraCum_eq_convolutionPower_real_Iic hneg hint hpos n hv]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr huv)

end LaplaceAndVolterra

end MeasureTheory.Measure

end
