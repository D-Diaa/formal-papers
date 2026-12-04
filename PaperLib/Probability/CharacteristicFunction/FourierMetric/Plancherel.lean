module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Probability.CharacteristicFunction.FourierMetric.Defs
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plancherel Representation of Cumulative Distribution Differences

This module establishes, under standard Lean axioms, the $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
integrability of differences of cumulative distribution functions `cdf μ - cdf ν` for Borel
probability measures on $\mathbb{R}$ with finite first moments, evaluates the angular-frequency
Bochner–Fourier transform of `cdf μ - cdf ν` as
$$\mathcal{F}_B(\mathrm{cdf}\,\mu - \mathrm{cdf}\,\nu)(\xi)
  = \frac{1}{\sqrt{2\pi}} \frac{\widehat{\mu}(\xi) - \widehat{\nu}(\xi)}{i\xi},$$
and deduces the Plancherel / homogeneous $\dot{H}_{-1}$ Sobolev identity
$$\int_{\mathbb{R}} (\mathrm{cdf}\,\mu(x) - \mathrm{cdf}\,\nu(x))^2\,dx
  = \frac{1}{2\pi}
    \int_{\mathbb{R}} \frac{\|\widehat{\mu}(\xi) - \widehat{\nu}(\xi)\|^2}{\xi^2}\,d\xi
  = \frac{1}{2\pi} \|\widehat{\mu} - \widehat{\nu}\|_{\dot{H}_{-1}}^2,$$
together with the half-line expectation identity
$\int_{(0,\infty)} (1 - \mathrm{cdf}\,\mu(x))\,dx = \int_{\mathbb{R}} x\,d\mu(x)$ for probability
measures supported on $[0, \infty)$.

## Main results

* `PaperLib.ProbabilityTheory.integrable_cdf_sub_cdf`: $L^1(\mathbb{R})$ integrability of
  `cdf μ - cdf ν`.
* `PaperLib.ProbabilityTheory.memLp_two_cdf_sub_cdf`: $L^2(\mathbb{R})$ membership of
  `cdf μ - cdf ν`.
* `PaperLib.ProbabilityTheory.bochnerFourier_cdf_sub_cdf`: explicit pointwise Bochner–Fourier
  transform of `cdf μ - cdf ν` at $\xi \neq 0$.
* `PaperLib.ProbabilityTheory.integral_cdf_sub_sq_eq`: Plancherel identity relating the
  $L^2(\mathbb{R})$ distance of CDFs to the $\dot{H}_{-1}$ Fourier distance.
* `PaperLib.ProbabilityTheory.integral_cdf_sub_sq_eq_homSobolevSq`: homogeneous $\dot{H}_{-1}$
  Sobolev formulation of the CDF Plancherel identity.
* `PaperLib.ProbabilityTheory.integral_one_sub_cdf_Ioi_eq`: half-line survival integral identity
  for nonnegative laws.

## References

* [G. Gabetta, G. Toscani, and B. Wennberg, *Metrics for probability distributions and the trend to
  equilibrium for solutions of the Boltzmann equation*, J. Stat. Phys. **81** (1995),
  901–934](https://doi.org/10.1007/bf02179298).
* [P. Billingsley, *Convergence of Probability Measures*, John Wiley & Sons,
  1999](https://doi.org/10.1002/9780470316962).
* [R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press,
  2002](https://doi.org/10.1017/cbo9780511755347).
* [L. Baringhaus and C. Franz, *On a new multivariate two-sample test*, J. Multivariate Anal.
  **88** (2003), no. 1, 190–206](https://doi.org/10.1016/s0047-259x(03)00079-4).
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory

section PlancherelCDF

/-- Difference of indicator functions `1_{y ≤ x} - 1_{z ≤ x}` expressed via `Set.Ico`. -/
private lemma indicator_Iic_sub_indicator_Iic (x y z : ℝ) :
    Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z =
    if y ≤ z then Set.indicator (Set.Ico y z) (fun _ : ℝ ↦ (1 : ℝ)) x
    else -Set.indicator (Set.Ico z y) (fun _ : ℝ ↦ (1 : ℝ)) x := by
  by_cases hyz : y ≤ z <;> by_cases hyx : y ≤ x <;> by_cases hzx : z ≤ x
  · have hxz : ¬(x < z) := not_lt.mpr hzx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxz]
  · have hxz : x < z := lt_of_not_ge hzx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxz]
  · linarith
  · have hxz : x < z := lt_of_not_ge hzx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxz]
  · have hxy : ¬(x < y) := not_lt.mpr hyx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxy]
  · linarith
  · have hxy : x < y := lt_of_not_ge hyx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxy]
  · have hxy : x < y := lt_of_not_ge hyx
    simp [Set.indicator, Set.mem_Iic, Set.mem_Ico, hyz, hyx, hzx, hxy]

/-- Product-measure integral formula for `cdf μ x - cdf ν x`. -/
private lemma cdf_sub_cdf_eq_integral_prod (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : ℝ) :
    cdf μ x - cdf ν x =
      ∫ p : ℝ × ℝ, (Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1 -
        Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2) ∂(μ.prod ν) := by
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1) (μ.prod ν) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact ((measurable_const.indicator measurableSet_Iic).comp
        measurable_fst).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs <;> norm_num
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2) (μ.prod ν) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact ((measurable_const.indicator measurableSet_Iic).comp
        measurable_snd).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs <;> norm_num
  rw [integral_sub hint1 hint2]
  have h1 : (∫ p : ℝ × ℝ, Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1 ∂(μ.prod ν)) =
      cdf μ x := by
    rw [integral_prod _ hint1]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      cdf_eq_real]
  have h2 : (∫ p : ℝ × ℝ, Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂(μ.prod ν)) =
      cdf ν x := by
    rw [integral_prod_symm _ hint2]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      cdf_eq_real]
  rw [h1, h2]

/-- Measurability of `(x, p) ↦ 1_{p.1 ≤ x} - 1_{p.2 ≤ x}` on `ℝ × (ℝ × ℝ)`. -/
private lemma measurable_cdfDiffKernel :
    Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      Set.indicator (Set.Iic q.1) (fun _ : ℝ ↦ (1 : ℝ)) q.2.1 -
        Set.indicator (Set.Iic q.1) (fun _ : ℝ ↦ (1 : ℝ)) q.2.2) := by
  have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.1 ≤ q.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd.fst measurable_fst)
      measurable_const measurable_const
  have h2 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ if q.2.2 ≤ q.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd.snd measurable_fst)
      measurable_const measurable_const
  convert h1.sub h2 using 1
  ext ⟨x, y, z⟩
  simp [Set.indicator, Set.mem_Iic]

/-- Joint integrability of the CDF difference kernel on `volume.prod (μ.prod ν)` under finite
first moments. -/
private lemma integrable_cdfDiffKernel (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun q : ℝ × (ℝ × ℝ) ↦
      Set.indicator (Set.Iic q.1) (fun _ : ℝ ↦ (1 : ℝ)) q.2.1 -
        Set.indicator (Set.Iic q.1) (fun _ : ℝ ↦ (1 : ℝ)) q.2.2)
      ((volume : Measure ℝ).prod (μ.prod ν)) := by
  rw [integrable_prod_iff' measurable_cdfDiffKernel.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ⟨y, z⟩ ↦ ?_, ?_⟩
  · have hrew : (fun x : ℝ ↦ Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
        Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z) =
        fun x : ℝ ↦ if y ≤ z then Set.indicator (Set.Ico y z) (fun _ : ℝ ↦ (1 : ℝ)) x
        else -Set.indicator (Set.Ico z y) (fun _ : ℝ ↦ (1 : ℝ)) x :=
      funext fun x ↦ indicator_Iic_sub_indicator_Iic x y z
    rw [hrew]
    by_cases hyz : y ≤ z
    · simp only [hyz, ↓reduceIte]
      exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
    · simp only [hyz, ↓reduceIte]
      exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
        |>.neg
  · have hnorm_eq : ∀ y z : ℝ,
        (∫ x : ℝ, ‖Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
          Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z‖) = |z - y| := by
      intro y z
      have hrew : (fun x : ℝ ↦ ‖Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
          Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z‖) =
          fun x : ℝ ↦ if y ≤ z then Set.indicator (Set.Ico y z) (fun _ : ℝ ↦ (1 : ℝ)) x
          else Set.indicator (Set.Ico z y) (fun _ : ℝ ↦ (1 : ℝ)) x := by
        ext x
        rw [indicator_Iic_sub_indicator_Iic]
        by_cases hyz : y ≤ z
        · simp only [hyz, ↓reduceIte, Real.norm_eq_abs]
          exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · simp only [hyz, ↓reduceIte, norm_neg, Real.norm_eq_abs]
          exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [hrew]
      by_cases hyz : y ≤ z
      · simp only [hyz, ↓reduceIte]
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hyz),
          abs_of_nonneg (sub_nonneg.mpr hyz)]
      · simp only [hyz, ↓reduceIte]
        have hzy : z ≤ y := (lt_of_not_ge hyz).le
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hzy),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzy)]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.2 - p.1|) (μ.prod ν) :=
      (hν.comp_snd μ |>.sub (hμ.comp_fst ν)).norm
    refine hint_prod.congr (ae_of_all _ fun ⟨y, z⟩ ↦ ?_)
    exact (hnorm_eq y z).symm

/-- For any two Borel probability measures on `ℝ` with finite first moments, their CDF difference
`cdf μ - cdf ν` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cdf_sub_cdf (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun x : ℝ ↦ cdf μ x - cdf ν x) := by
  have hcongr : (fun x : ℝ ↦ cdf μ x - cdf ν x) = fun x : ℝ ↦
      ∫ p : ℝ × ℝ, (Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1 -
        Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2) ∂(μ.prod ν) :=
    funext fun x ↦ cdf_sub_cdf_eq_integral_prod μ ν x
  rw [hcongr]
  exact (integrable_cdfDiffKernel μ ν hμ hν).integral_prod_left

/-- For any two Borel probability measures on `ℝ` with finite first moments, their CDF difference
`cdf μ - cdf ν` belongs to `L²(ℝ)`. -/
theorem memLp_two_cdf_sub_cdf (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    MemLp (fun x : ℝ ↦ cdf μ x - cdf ν x) 2 := by
  have hint : Integrable (fun x : ℝ ↦ cdf μ x - cdf ν x) :=
    integrable_cdf_sub_cdf μ ν hμ hν
  refine (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr ?_
  refine hint.norm.mono' (hint.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ ?_)
  have hle1 : |cdf μ x - cdf ν x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [cdf_nonneg μ x, cdf_le_one ν x]
    · linarith [cdf_le_one μ x, cdf_nonneg ν x]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs]
  nlinarith [abs_nonneg (cdf μ x - cdf ν x)]

/-- Explicit oscillatory integral of `1_{y ≤ x} - 1_{z ≤ x}` against `exp (-i ξ x)` for `ξ ≠ 0`. -/
private lemma integral_cdfDiffKernel_mul_exp (y z : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ x : ℝ, ((Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
        Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z : ℝ) : ℂ) *
      Complex.exp (-(ξ * x : ℂ) * Complex.I)) =
    (Complex.exp (-(ξ * y : ℂ) * Complex.I) - Complex.exp (-(ξ * z : ℂ) * Complex.I)) /
      (Complex.I * ξ) := by
  have hc : -Complex.I * (ξ : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hξ]
  have hinterv : ∀ a b : ℝ, a ≤ b →
      (∫ x : ℝ, (Set.indicator (Set.Ico a b) (fun _ : ℝ ↦ (1 : ℂ)) x) *
        Complex.exp (-(ξ * x : ℂ) * Complex.I)) =
      (Complex.exp (-(ξ * a : ℂ) * Complex.I) - Complex.exp (-(ξ * b : ℂ) * Complex.I)) /
        (Complex.I * ξ) := by
    intro a b hab
    have hrew : (fun x : ℝ ↦ (Set.indicator (Set.Ico a b) (fun _ : ℝ ↦ (1 : ℂ)) x) *
        Complex.exp (-(ξ * x : ℂ) * Complex.I)) =
        Set.indicator (Set.Ico a b) (fun x : ℝ ↦ Complex.exp ((-Complex.I * ξ) * x)) := by
      ext x
      by_cases hx : x ∈ Set.Ico a b
      · simp only [hx, Set.indicator_of_mem, one_mul]
        congr 1
        ring
      · simp [hx]
    rw [hrew, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_exp_mul_complex hc]
    have ha : (-Complex.I * (ξ : ℂ)) * (a : ℂ) = -(ξ * a : ℂ) * Complex.I := by ring
    have hb : (-Complex.I * (ξ : ℂ)) * (b : ℂ) = -(ξ * b : ℂ) * Complex.I := by ring
    rw [ha, hb]
    field_simp
    ring
  have hcongr : (fun x : ℝ ↦ ((Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) y -
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) z : ℝ) : ℂ) *
      Complex.exp (-(ξ * x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ if y ≤ z then
        (Set.indicator (Set.Ico y z) (fun _ : ℝ ↦ (1 : ℂ)) x) *
          Complex.exp (-(ξ * x : ℂ) * Complex.I)
      else
        -((Set.indicator (Set.Ico z y) (fun _ : ℝ ↦ (1 : ℂ)) x) *
          Complex.exp (-(ξ * x : ℂ) * Complex.I)) := by
    ext x
    rw [indicator_Iic_sub_indicator_Iic]
    by_cases hyz : y ≤ z
    · simp only [hyz, ↓reduceIte]
      by_cases hx : x ∈ Set.Ico y z <;> simp [hx]
    · simp only [hyz, ↓reduceIte, Complex.ofReal_neg, neg_mul]
      by_cases hx : x ∈ Set.Ico z y <;> simp [hx]
  rw [hcongr]
  by_cases hyz : y ≤ z
  · simp only [hyz, ↓reduceIte]
    exact hinterv y z hyz
  · simp only [hyz, ↓reduceIte, integral_neg]
    have hzy : z ≤ y := (lt_of_not_ge hyz).le
    rw [hinterv z y hzy]
    ring

/-- **Pointwise Bochner–Fourier transform of `cdf μ - cdf ν`**: for any two probability measures
`μ, ν` on `ℝ` with finite first moments and every `ξ ≠ 0`,
`bochnerFourier (fun x ↦ Complex.ofReal (cdf μ x - cdf ν x)) ξ =
  ((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) • ((measureFourier μ ξ - measureFourier ν ξ) / (I * ξ))`. -/
theorem bochnerFourier_cdf_sub_cdf (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {ξ : ℝ} (hξ : ξ ≠ 0) :
    bochnerFourier (fun x : ℝ ↦ Complex.ofReal (cdf μ x - cdf ν x)) ξ =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((measureFourier μ ξ - measureFourier ν ξ) / (Complex.I * ξ)) := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  let K : ℝ → ℝ × ℝ → ℝ := fun x p ↦
    Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1 -
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2
  let F : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
    Complex.exp (-((q.1 * ξ : ℝ) : ℂ) * Complex.I) * Complex.ofReal (K q.1 q.2)
  have hK_int : Integrable (Function.uncurry K) ((volume : Measure ℝ).prod (μ.prod ν)) :=
    integrable_cdfDiffKernel μ ν hμ hν
  have hF_meas : AEStronglyMeasurable F ((volume : Measure ℝ).prod (μ.prod ν)) := by
    have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        Complex.exp (-((q.1 * ξ : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (h1.mul (Complex.measurable_ofReal.comp measurable_cdfDiffKernel)).aestronglyMeasurable
  have hF_int : Integrable F ((volume : Measure ℝ).prod (μ.prod ν)) := by
    refine hK_int.norm.mono' hF_meas (ae_of_all _ fun ⟨x, p⟩ ↦ ?_)
    dsimp only [F, Function.uncurry]
    rw [norm_mul,
      show -((x * ξ : ℝ) : ℂ) * Complex.I = Complex.I * ((-(x * ξ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
  have hL : (∫ x : ℝ, Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I) •
      Complex.ofReal (cdf μ x - cdf ν x)) =
      ∫ x : ℝ, ∫ p : ℝ × ℝ, F (x, p) ∂(μ.prod ν) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, cdf_sub_cdf_eq_integral_prod μ ν x, ← integral_complex_ofReal,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [F, K]
    push_cast
    ring_nf
  rw [hL, integral_integral_swap hF_int]
  have hinner : (∫ p : ℝ × ℝ, ∫ x : ℝ, F (x, p) ∂volume ∂(μ.prod ν)) =
      ∫ p : ℝ × ℝ, (Complex.exp (-(ξ * p.1 : ℂ) * Complex.I) -
        Complex.exp (-(ξ * p.2 : ℂ) * Complex.I)) / (Complex.I * ξ) ∂(μ.prod ν) := by
    refine integral_congr_ae (.of_forall fun ⟨y, z⟩ ↦ ?_)
    dsimp only
    have hrew : (fun x : ℝ ↦ F (x, (y, z))) = fun x : ℝ ↦
        Complex.ofReal (K x (y, z)) * Complex.exp (-(ξ * x : ℂ) * Complex.I) := by
      ext x
      dsimp only [F, K]
      push_cast
      ring_nf
    rw [hrew]
    exact integral_cdfDiffKernel_mul_exp y z hξ
  rw [hinner]
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(ξ * p.1 : ℂ) * Complex.I))
      (μ.prod ν) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (-(ξ * p.1 : ℂ) * Complex.I)).aestronglyMeasurable
    · rw [show -(ξ * p.1 : ℂ) * Complex.I = Complex.I * ((-(ξ * p.1) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(ξ * p.2 : ℂ) * Complex.I))
      (μ.prod ν) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (-(ξ * p.2 : ℂ) * Complex.I)).aestronglyMeasurable
    · rw [show -(ξ * p.2 : ℂ) * Complex.I = Complex.I * ((-(ξ * p.2) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hp1 hp2]
  have hi1 : (∫ p : ℝ × ℝ, Complex.exp (-(ξ * p.1 : ℂ) * Complex.I) ∂(μ.prod ν)) =
      measureFourier μ ξ := by
    rw [integral_prod _ hp1]
    simp only [integral_const, probReal_univ, one_smul, measureFourier_apply]
  have hi2 : (∫ p : ℝ × ℝ, Complex.exp (-(ξ * p.2 : ℂ) * Complex.I) ∂(μ.prod ν)) =
      measureFourier ν ξ := by
    rw [integral_prod_symm _ hp2]
    simp only [integral_const, probReal_univ, one_smul, measureFourier_apply]
  rw [hi1, hi2]

/-- **Plancherel / $\dot{H}_{-1}$ CDF Identity**: for any two Borel probability measures `μ, ν` on
`ℝ` with finite first moments,
`∫ x, (cdf μ x - cdf ν x) ^ 2 =
  (2 * π)⁻¹ * ∫ ξ, ‖measureFourier μ ξ - measureFourier ν ξ‖ ^ 2 / ξ ^ 2`. -/
theorem integral_cdf_sub_sq_eq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, ‖measureFourier μ ξ - measureFourier ν ξ‖ ^ 2 / ξ ^ 2 := by
  let g : ℝ → ℂ := fun x ↦ Complex.ofReal (cdf μ x - cdf ν x)
  have hg_int : Integrable g := (integrable_cdf_sub_cdf μ ν hμ hν).ofReal
  have hg_l2 : MemLp g 2 := (memLp_two_cdf_sub_cdf μ ν hμ hν).ofReal
  have hpl := hg_int.integral_norm_sq_bochnerFourier_eq hg_l2
  have hL : ∫ x : ℝ, ‖g x‖ ^ 2 = ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖bochnerFourier g ξ‖ ^ 2 =
        (2 * Real.pi)⁻¹ * (‖measureFourier μ ξ - measureFourier ν ξ‖ ^ 2 / ξ ^ 2) := by
    have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with ξ hξ
    rw [bochnerFourier_cdf_sub_cdf μ ν hμ hν hξ, Complex.real_smul, norm_mul, norm_div,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs, mul_pow, div_pow,
      sq_abs]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hpow : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
      ring
    rw [hpow]
  rw [← hL, ← hpl, integral_congr_ae hae, integral_const_mul]

/-- **Plancherel / $\dot{H}_{-1}$ CDF Identity in homogeneous Sobolev notation**:
`∫ x, (cdf μ x - cdf ν x) ^ 2 =
  (2 * π)⁻¹ * homSobolevSq 1 (fun ξ ↦ measureFourier μ ξ - measureFourier ν ξ)`. -/
theorem integral_cdf_sub_sq_eq_homSobolevSq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 =
      (2 * Real.pi)⁻¹ * homSobolevSq 1 (fun ξ : ℝ ↦ measureFourier μ ξ - measureFourier ν ξ) := by
  rw [integral_cdf_sub_sq_eq μ ν hμ hν, homSobolevSq_def]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hpow : |ξ| ^ (-2 * (1 : ℝ)) = (ξ ^ 2)⁻¹ := by
    rw [show (-2 * (1 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, sq_abs]
  dsimp only
  rw [hpow, inv_mul_eq_div]

/-- **Half-line survival expectation identity**: for a Borel probability measure `μ` supported on
`[0, ∞)` (`μ (Set.Iio 0) = 0`) with finite first moment,
`∫ x in Set.Ioi 0, (1 - cdf μ x) = ∫ x, x ∂μ`. -/
theorem integral_one_sub_cdf_Ioi_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) (hμ : Integrable id μ) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - cdf μ x) = ∫ x : ℝ, x ∂μ := by
  have hzero_neg : ∀ x < (0 : ℝ), cdf (Measure.dirac 0) x - cdf μ x = 0 := by
    intro x hx
    have h1 : cdf (Measure.dirac 0) x = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem (not_le.mpr hx), ENNReal.toReal_zero]
    have h2 : cdf μ x = 0 := by
      rw [cdf_eq_real, measureReal_eq_zero_iff]
      exact measure_mono_null (fun y hy ↦ lt_of_le_of_lt hy hx) hsupp
    rw [h1, h2, sub_zero]
  have hpos_eq : ∀ x ∈ Set.Ioi (0 : ℝ), cdf (Measure.dirac 0) x - cdf μ x = 1 - cdf μ x := by
    intro x hx
    have h1 : cdf (Measure.dirac 0) x = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (le_of_lt hx)]
      simp
    rw [h1]
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), (1 - cdf μ x)) =
      ∫ x : ℝ, (cdf (Measure.dirac 0) x - cdf μ x) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hx_lt | hx_gt
    · rw [Set.indicator_of_notMem (not_lt.mpr hx_lt.le), hzero_neg x hx_lt]
    · rw [Set.indicator_of_mem hx_gt, hpos_eq x hx_gt]
  rw [hIoi]
  let K : ℝ → ℝ × ℝ → ℝ := fun x p ↦
    Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.1 -
      Set.indicator (Set.Iic x) (fun _ : ℝ ↦ (1 : ℝ)) p.2
  have hK_int : Integrable (Function.uncurry K)
      ((volume : Measure ℝ).prod ((Measure.dirac (0 : ℝ)).prod μ)) :=
    integrable_cdfDiffKernel (Measure.dirac 0) μ (integrable_dirac (by simp)) hμ
  have hL : (∫ x : ℝ, (cdf (Measure.dirac 0) x - cdf μ x)) =
      ∫ x : ℝ, ∫ p : ℝ × ℝ, K x p ∂((Measure.dirac (0 : ℝ)).prod μ) :=
    integral_congr_ae (.of_forall fun x ↦ cdf_sub_cdf_eq_integral_prod (Measure.dirac 0) μ x)
  rw [hL, integral_integral_swap hK_int]
  have hinner : ∀ p : ℝ × ℝ, (∫ x : ℝ, K x p ∂volume) = p.2 - p.1 := by
    intro ⟨y, z⟩
    have hrew : (fun x : ℝ ↦ K x (y, z)) = fun x : ℝ ↦
        if y ≤ z then Set.indicator (Set.Ico y z) (fun _ : ℝ ↦ (1 : ℝ)) x
        else -Set.indicator (Set.Ico z y) (fun _ : ℝ ↦ (1 : ℝ)) x :=
      funext fun x ↦ indicator_Iic_sub_indicator_Iic x y z
    rw [hrew]
    by_cases hyz : y ≤ z
    · simp only [hyz, ↓reduceIte]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hyz)]
    · simp only [hyz, ↓reduceIte, integral_neg]
      have hzy : z ≤ y := (lt_of_not_ge hyz).le
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hzy)]
      ring
  simp_rw [hinner]
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2) ((Measure.dirac (0 : ℝ)).prod μ) :=
    hμ.comp_snd (Measure.dirac 0)
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1) ((Measure.dirac (0 : ℝ)).prod μ) :=
    (integrable_dirac (f := fun x : ℝ ↦ x) (by simp)).comp_fst μ
  rw [integral_sub hp2 hp1]
  have hi2 : (∫ p : ℝ × ℝ, p.2 ∂((Measure.dirac (0 : ℝ)).prod μ)) = ∫ x : ℝ, x ∂μ := by
    rw [integral_prod_symm _ hp2]
    simp
  have hi1 : (∫ p : ℝ × ℝ, p.1 ∂((Measure.dirac (0 : ℝ)).prod μ)) = 0 := by
    rw [integral_prod _ hp1]
    simp
  rw [hi2, hi1, sub_zero]

end PlancherelCDF

end PaperLib.ProbabilityTheory
