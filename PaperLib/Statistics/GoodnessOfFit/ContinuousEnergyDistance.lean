module

public import PaperLib.Statistics.GoodnessOfFit.EnergyScore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity

/-!
# Measure-Theoretic Energy Distance and Fourier Representation

Measure-theoretic squared Energy Distance on seminormed spaces, exact bridge to empirical
ensembles via `TauCeti.Probability.empiricalMeasureOfFintype`, Székely--Rizzo's Proposition 1
Fourier representation on `EuclideanSpace ℝ (Fin d)` proved via Gamma--Gaussian--Tonelli
reductions without polar coordinates, unconditional nonnegativity, exact equality
characterization $\mathcal{E}^2(\mu, \nu) = 0 \iff \mu = \nu$, and concrete non-degenerate
witnesses.

## Main declarations and source correspondence (`ContinuousEnergyDistance.tex`)

- `\label{def:st-gof-continuous-energy-distance-measure}`: `Statistics.measureEnergyDistanceSq`,
  `Statistics.measureEnergyDistanceSq_def`.
- `\label{prop:st-gof-continuous-energy-distance-basic}`:
  `Statistics.measureEnergyDistanceSq_self`, `Statistics.measureEnergyDistanceSq_symm`,
  `Statistics.integrable_norm_sub_prod`,
  `Statistics.measureEnergyDistanceSq_eq_integral_integral`,
  `Statistics.measureEnergyDistanceSq_dirac_dirac`,
  `Statistics.measureEnergyDistanceSq_empiricalMeasureOfFintype`.
- `\label{lem:st-gof-continuous-energy-distance-kernel}`:
  `Statistics.integrable_one_sub_cos_inner_div_norm_pow`,
  `Statistics.integral_one_sub_cos_inner_div_norm_pow`.
- `\label{thm:st-gof-continuous-energy-distance-fourier}`:
  `Statistics.integrable_norm_sub_charFun_div_norm_pow`,
  `Statistics.measureEnergyDistanceSq_eq_fourier`.
- `\label{thm:st-gof-continuous-energy-distance-metric}`:
  `Statistics.measureEnergyDistanceSq_nonneg`, `Statistics.measureEnergyDistanceSq_eq_zero_iff`.
- `\label{rem:st-gof-continuous-energy-distance-witnesses}`:
  `Statistics.exists_nontrivial_measureEnergyDistanceSq_dirac`,
  `Statistics.exists_nontrivial_measureEnergyDistanceSq_empirical`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Statistics

/-! ### Measure-Level Squared Energy Distance and Empirical Bridge -/

section MeasureEnergyDistance

/-- Measure-theoretic squared Energy Distance
$2 \int \|x - y\|\,\mathrm{d}(\mu \otimes \nu)(x, y)
- \int \|x - x'\|\,\mathrm{d}(\mu \otimes \mu)(x, x')
- \int \|y - y'\|\,\mathrm{d}(\nu \otimes \nu)(y, y')$
between two Borel measures on a seminormed additive commutative group. -/
noncomputable def measureEnergyDistanceSq {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : Measure E) : ℝ :=
  2 * (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod ν))

/-- Definitional expansion of `Statistics.measureEnergyDistanceSq`. -/
theorem measureEnergyDistanceSq_def {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) :
    measureEnergyDistanceSq μ ν =
      2 * (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod ν)) := by
  rw [measureEnergyDistanceSq]

/-- Self-distance vanishing: `Statistics.measureEnergyDistanceSq μ μ = 0`. -/
@[simp, grind =]
theorem measureEnergyDistanceSq_self {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : measureEnergyDistanceSq μ μ = 0 := by
  rw [measureEnergyDistanceSq_def]
  ring

/-- Symmetry of `Statistics.measureEnergyDistanceSq` for s-finite measures. -/
theorem measureEnergyDistanceSq_symm {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    measureEnergyDistanceSq μ ν = measureEnergyDistanceSq ν μ := by
  rw [measureEnergyDistanceSq_def, measureEnergyDistanceSq_def]
  rw [show (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) = ∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod μ) by
    rw [← integral_prod_swap (μ := μ) (ν := ν) (fun p : E × E ↦ ‖p.1 - p.2‖)]
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]]
  ring

/-- Product-measure integrability of `p ↦ ‖p.1 - p.2‖` for finite measures with finite first
moments on a second-countable opens-measurable seminormed group. -/
theorem integrable_norm_sub_prod {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun y ↦ ‖y‖) ν) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (μ.prod ν) := by
  have hm : Measurable (fun p : E × E ↦ ‖p.1 - p.2‖) :=
    Continuous.measurable2 (c := fun x y : E ↦ ‖x - y‖)
      (continuous_fst.sub continuous_snd).norm measurable_fst measurable_snd
  refine ((hμ.comp_fst ν).add (hν.comp_snd μ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sub_le p.1 p.2

/-- Iterated Fubini integral representation of `Statistics.measureEnergyDistanceSq`. -/
theorem measureEnergyDistanceSq_eq_integral_integral {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (hμν : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (μ.prod ν))
    (hμμ : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (μ.prod μ))
    (hνν : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (ν.prod ν)) :
    measureEnergyDistanceSq μ ν =
      2 * (∫ x, ∫ y, ‖x - y‖ ∂ν ∂μ) - (∫ x, ∫ y, ‖x - y‖ ∂μ ∂μ) -
        (∫ x, ∫ y, ‖x - y‖ ∂ν ∂ν) := by
  rw [measureEnergyDistanceSq_def, integral_prod _ hμν, integral_prod _ hμμ, integral_prod _ hνν]

/-- Evaluation of `Statistics.measureEnergyDistanceSq` on two Dirac point masses. -/
theorem measureEnergyDistanceSq_dirac_dirac {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x y : E) :
    measureEnergyDistanceSq (Measure.dirac x) (Measure.dirac y) = 2 * ‖x - y‖ := by
  rw [measureEnergyDistanceSq_def, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
    Measure.dirac_prod_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp

private lemma integral_prod_empiricalMeasureOfFintype {E α β : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (a : α → E) (b : β → E) (f : E × E → ℝ) :
    (∫ z : E × E, f z ∂((TauCeti.Probability.empiricalMeasureOfFintype a : Measure E).prod
        (TauCeti.Probability.empiricalMeasureOfFintype b : Measure E))) =
      (∑ i : α, ∑ j : β, f (a i, b j)) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  let cα : ℝ≥0∞ := ((Fintype.card α : ℕ) : ℝ≥0∞)⁻¹
  let cβ : ℝ≥0∞ := ((Fintype.card β : ℕ) : ℝ≥0∞)⁻¹
  have hμ : (TauCeti.Probability.empiricalMeasureOfFintype a : Measure E) =
      Measure.sum (fun i : α ↦ cα • Measure.dirac (a i)) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Measure.sum_fintype]
  have hν : (TauCeti.Probability.empiricalMeasureOfFintype b : Measure E) =
      Measure.sum (fun j : β ↦ cβ • Measure.dirac (b j)) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Measure.sum_fintype]
  have hprod :
      ((TauCeti.Probability.empiricalMeasureOfFintype a : Measure E).prod
        (TauCeti.Probability.empiricalMeasureOfFintype b : Measure E)) =
      Measure.sum (fun p : α × β ↦ (cα * cβ) • Measure.dirac (a p.1, b p.2)) := by
    rw [hμ, hν, Measure.prod_sum]
    congr 1; ext p
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul]
  have hfin : cα * cβ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [hprod, integral_sum_dirac (fun _ ↦ hfin), tsum_fintype, ENNReal.toReal_mul]
  simp_rw [cα, cβ, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

/-- Exact empirical bridge: `Statistics.measureEnergyDistanceSq` of two finite-population
empirical measures `TauCeti.Probability.empiricalMeasureOfFintype` equals
`Statistics.energyDistanceSq` on `Finset.univ`. -/
theorem measureEnergyDistanceSq_empiricalMeasureOfFintype {E ι κ : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (u : ι → E) (v : κ → E) :
    measureEnergyDistanceSq
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype v : Measure E) =
      energyDistanceSq Finset.univ Finset.univ u v := by
  rw [measureEnergyDistanceSq_def, energyDistanceSq_def,
    integral_prod_empiricalMeasureOfFintype u v (fun p ↦ ‖p.1 - p.2‖),
    integral_prod_empiricalMeasureOfFintype u u (fun p ↦ ‖p.1 - p.2‖),
    integral_prod_empiricalMeasureOfFintype v v (fun p ↦ ‖p.1 - p.2‖)]
  simp only [Finset.card_univ]
  ring

end MeasureEnergyDistance

/-! ### Székely--Rizzo Fourier Representation on Euclidean Space -/

section FourierRepresentation

private lemma one_sub_exp_neg_mul_sq_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    0 ≤ 1 - Real.exp (-a * r ^ 2) := by
  linarith [Real.exp_le_one_iff.mpr (show -a * r ^ 2 ≤ 0 by nlinarith [sq_nonneg r])]

private lemma one_sub_exp_neg_mul_sq_le (a r : ℝ) :
    1 - Real.exp (-a * r ^ 2) ≤ a * r ^ 2 := by
  linarith [Real.add_one_le_exp (-a * r ^ 2)]

private lemma integrableOn_Ioi_one_sub_exp_div_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2) (Set.Ioi 0) :=
    ContinuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn)
      (continuous_pow 2).continuousOn fun r hr ↦ pow_ne_zero 2 (ne_of_gt hr)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := a) (hs := by simp [Real.volume_Ioc])).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrpos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (one_sub_exp_neg_mul_sq_nonneg ha r) hrpos.le)]
    exact (div_le_iff₀ hrpos).mpr (one_sub_exp_neg_mul_sq_le a r)
  · have hinv : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hinv.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hrpow : r ^ (-2 : ℝ) = 1 / r ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le,
        Real.rpow_natCast, one_div]
    rw [hrpow, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (one_sub_exp_neg_mul_sq_nonneg ha r) (sq_nonneg r))]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * r ^ 2)]) (sq_nonneg r)

private lemma integral_Ioi_one_sub_exp_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * r ^ 2)) / r ^ 2 =
      Real.sqrt Real.pi * Real.sqrt a := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else -(1 - Real.exp (-a * r ^ 2)) / r
    let F' : ℝ → ℝ := fun r ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2 - 2 * a * Real.exp (-a * r ^ 2)
    have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
      have hbound : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ici 0), ‖F r‖ ≤ a * r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · simp [F]
        · simp only [F, hrpos.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_pos hrpos, abs_of_nonneg (one_sub_exp_neg_mul_sq_nonneg hapos.le r)]
          rw [div_le_iff₀ hrpos]
          nlinarith [one_sub_exp_neg_mul_sq_le a r]
      have hc : Continuous (fun r : ℝ ↦ a * r) := continuous_const.mul continuous_id
      exact squeeze_zero_norm' hbound
        (by simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ici 0) (x := 0))
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' r) r := by
      intro r hr
      have hrne : r ≠ 0 := ne_of_gt hr
      have hF_eq : F =ᶠ[𝓝 r] fun t ↦ -(1 - Real.exp (-a * t ^ 2)) / t := by
        filter_upwards [eventually_ne_nhds hrne] with t ht; simp [F, ht]
      have hpow : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * r) r := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 r).const_mul (-a)
      have hnum : HasDerivAt (fun t : ℝ ↦ -(1 - Real.exp (-a * t ^ 2)))
          (Real.exp (-a * r ^ 2) * (-2 * a * r)) r :=
        ((hpow.exp.const_sub 1).neg).congr_deriv (neg_neg _)
      refine ((hnum.div (hasDerivAt_id r) hrne).congr_of_eventuallyEq hF_eq).congr_deriv ?_
      simp only [F', id_eq]; field_simp [hrne]; ring
    have hF'int : IntegrableOn F' (Set.Ioi 0) :=
      (integrableOn_Ioi_one_sub_exp_div_sq hapos.le).sub
        ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hapos).const_mul (2 * a))
    have htop : Tendsto F atTop (𝓝 0) := by
      have hbound : ∀ᶠ r : ℝ in atTop, ‖F r‖ ≤ r⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        simp only [F, hr.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_pos hr, abs_of_nonneg (one_sub_exp_neg_mul_sq_nonneg hapos.le r), inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * r ^ 2)]) hr.le
      exact squeeze_zero_norm' hbound tendsto_inv_atTop_zero
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'int htop
    rw [show F 0 = 0 by simp [F], sub_zero] at hftc
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), F' r =
        (∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * r ^ 2)) / r ^ 2) -
          2 * a * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-a * r ^ 2) := by
      rw [integral_sub (integrableOn_Ioi_one_sub_exp_div_sq hapos.le)
        ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hapos).const_mul (2 * a)), integral_const_mul]
    rw [hsplit, integral_gaussian_Ioi] at hftc
    have hgauss : 2 * a * (Real.sqrt (Real.pi / a) / 2) = Real.sqrt Real.pi * Real.sqrt a := by
      rw [Real.sqrt_div Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr hapos).ne']
      nlinarith [Real.mul_self_sqrt hapos.le]
    linarith

private lemma ae_ne_zero_euclideanSpace (d : ℕ) [NeZero d] :
    ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume, t ≠ 0 := by
  rw [ae_iff]
  have hsing :
      {t : EuclideanSpace ℝ (Fin d) | ¬ t ≠ 0} = ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext t; simp
  rw [hsing, ← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) = {0} := by
    ext x; simp
  rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d)) Real.volume_singleton

private lemma integrable_and_integral_one_sub_cos_mul_exp {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) ∧
      (∫ t : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) =
        (Real.pi / u) ^ ((d : ℝ) / 2) * (1 - Real.exp (-‖z‖ ^ 2 / (4 * u))) := by
  have hbu : 0 < (u : ℂ).re := by simpa using hu
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hbu 0 z
  have hz := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hbu Complex.I z
  have hre0 : ∀ t : EuclideanSpace ℝ (Fin d),
      (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + 0 * (⟪z, t⟫ : ℂ))).re =
        Real.exp (-u * ‖t‖ ^ 2) := fun t ↦ by
    simp only [zero_mul, add_zero]
    rw [show -(u : ℂ) * (‖t‖ : ℂ) ^ 2 = ((-u * ‖t‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hrez : ∀ t : EuclideanSpace ℝ (Fin d),
      (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪z, t⟫ : ℂ))).re =
        Real.exp (-u * ‖t‖ ^ 2) * Real.cos ⟪t, z⟫ := fun t ↦ by
    rw [Complex.exp_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add]
    have hsqre : ((‖t‖ : ℂ) ^ 2).re = ‖t‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hsqim : ((‖t‖ : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp [hsqre, hsqim, real_inner_comm z t]
  have hint0r : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + 0 * (⟪z, t⟫ : ℂ))).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp h0
  have hintzr : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪z, t⟫ : ℂ))).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hz
  have hint_sub : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) := by
    refine (hint0r.sub hintzr).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; simp only [Pi.sub_apply, hre0 t, hrez t]; ring
  refine ⟨hint_sub, ?_⟩
  have hre_sub :
      (∫ t : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) =
        ((∫ t : EuclideanSpace ℝ (Fin d),
            Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + 0 * (⟪z, t⟫ : ℂ))) -
          ∫ t : EuclideanSpace ℝ (Fin d),
            Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪z, t⟫ : ℂ))).re := by
    have h0_eq : (∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + 0 * (⟪z, t⟫ : ℂ))).re =
        ∫ t, (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + 0 * (⟪z, t⟫ : ℂ))).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm h0).symm
    have hz_eq : (∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪z, t⟫ : ℂ))).re =
        ∫ t, (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪z, t⟫ : ℂ))).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hz).symm
    rw [Complex.sub_re, h0_eq, hz_eq, ← integral_sub hint0r hintzr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [hre0 t, hrez t]; ring
  rw [hre_sub,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hbu 0 z,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hbu Complex.I z]
  have hpref : ((Real.pi : ℂ) / (u : ℂ)) ^ (Fintype.card (Fin d) / 2 : ℂ) =
      (((Real.pi / u) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Fintype.card_fin, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hexp0 : Complex.exp (0 ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (u : ℂ))) = 1 := by simp
  have hexpI : Complex.exp (Complex.I ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (u : ℂ))) =
      ((Real.exp (-‖z‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
    rw [Complex.I_sq, show (-1 : ℂ) * (‖z‖ : ℂ) ^ 2 / (4 * (u : ℂ)) =
      ((-‖z‖ ^ 2 / (4 * u) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [hpref, hexp0, mul_one, hexpI, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  ring

private lemma lintegral_one_sub_exp_mul_rpow_neg_half (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-a / (4 * u))))) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.sqrt a) := by
  let φ : ℝ → ℝ := fun r ↦ (4 * r ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun r ↦ -(2 * r ^ 3)⁻¹
  have himg : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ by positivity, fun hu ↦ ⟨(2 * Real.sqrt u)⁻¹, by positivity, ?_⟩⟩
    dsimp only [φ]; rw [inv_pow, mul_pow, Real.sq_sqrt hu.le]; field_simp [hu.ne']; ring
  have hinj : Set.InjOn φ (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    have h1 : 4 * r₁ ^ 2 = 4 * r₂ ^ 2 := inv_injective h
    exact (sq_eq_sq₀ hr₁.le hr₂.le).mp (by linarith)
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' r) (Set.Ioi 0) r :=
    fun r (hr : 0 < r) ↦ by
      have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (8 * r) r :=
        ((hasDerivAt_pow 2 r).const_mul 4).congr_deriv (by ring)
      refine (h4.inv (by positivity)).hasDerivWithinAt.congr_deriv ?_
      dsimp only [φ']; field_simp [hr.ne']; ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hrw : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal |φ' r| *
        ENNReal.ofReal ((φ r) ^ (-1 / 2 : ℝ) * (1 - Real.exp (-a / (4 * φ r))))) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-a * r ^ 2)) / r ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have habs : |φ' r| = (2 * r ^ 3)⁻¹ := by
      dsimp only [φ']; rw [abs_neg, abs_of_pos (by positivity)]
    have hpow : (φ r) ^ (-1 / 2 : ℝ) = 2 * r := by
      dsimp only [φ]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv, ← Real.sqrt_eq_rpow,
        show 4 * r ^ 2 = (2 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hexp : -a / (4 * φ r) = -a * r ^ 2 := by dsimp only [φ]; field_simp [hr.ne']
    rw [habs, hpow, hexp]; field_simp [hr.ne']
  have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ (1 - Real.exp (-a * r ^ 2)) / r ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦
      div_nonneg (one_sub_exp_neg_mul_sq_nonneg ha r) (sq_nonneg r)
  rw [hrw, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_one_sub_exp_div_sq ha) hnn,
    integral_Ioi_one_sub_exp_div_sq ha]

private lemma lintegral_one_sub_cos_inner_div_norm_pow {d : ℕ} [NeZero d]
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ t : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.Gamma (((d : ℝ) + 1) / 2) *
          ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)))) =
      ENNReal.ofReal (Real.pi ^ (((d : ℝ) + 1) / 2) * ‖z‖) := by
  let s : ℝ := ((d : ℝ) + 1) / 2
  have hs : 0 < s := by positivity
  have hGamma_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ := fun t u ↦
    ENNReal.ofReal ((1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1))
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ 1 - Real.cos ⟪p.1, z⟫) :=
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_fst.inner continuous_const))).measurable
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-p.2 * ‖p.1‖ ^ 2)) :=
      (Real.continuous_exp.comp
        ((continuous_snd.neg).mul (continuous_norm.comp continuous_fst |>.pow 2))).measurable
    exact (hm1.mul hm2).mul (measurable_snd.pow_const (s - 1))
  have hlhs :
      (∫⁻ t : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.Gamma s * ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)))) =
        ∫⁻ t : EuclideanSpace ℝ (Fin d), ∫⁻ u in Set.Ioi (0 : ℝ), Φ t u := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero_euclideanSpace d] with t ht
    have htnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
    have hcos : 0 ≤ 1 - Real.cos ⟪t, z⟫ := sub_nonneg.mpr (Real.cos_le_one _)
    have hgamma_t :
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1) =
          Real.Gamma s / ‖t‖ ^ (d + 1) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      have hgr := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1) (b := ‖t‖ ^ 2)
        one_pos (by dsimp [s]; linarith) (sq_pos_of_pos htnorm)
      have hrw : (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-‖t‖ ^ 2 * u ^ (1 : ℝ))) =
          fun u : ℝ ↦ Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1) := by
        ext u; simp only [Real.rpow_one]; ring_nf
      have hpow : (‖t‖ ^ 2) ^ (-(s - 1 + 1) / 1) = (‖t‖ ^ (d + 1))⁻¹ := by
        rw [show -(s - 1 + 1) / 1 = -(((d : ℝ) + 1) / 2) by dsimp [s]; ring,
          ← Real.rpow_two ‖t‖, ← Real.rpow_mul htnorm.le,
          show (2 : ℝ) * -(((d : ℝ) + 1) / 2) = -(((d + 1 : ℕ) : ℝ)) by push_cast; ring,
          Real.rpow_neg htnorm.le, Real.rpow_natCast]
      rw [hrw] at hgr
      rw [hgr, hpow, show (s - 1 + 1) / 1 = s by ring, div_one, mul_one, div_eq_mul_inv, mul_comm]
    have hint_t :
        IntegrableOn (fun u : ℝ ↦ Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1)) (Set.Ioi 0) := by
      by_contra hnot
      have h0 := integral_undef hnot
      rw [h0] at hgamma_t
      linarith [div_pos hGamma_pos (pow_pos htnorm (d + 1))]
    have hmul_int :
        IntegrableOn (fun u : ℝ ↦ (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1))
          (Set.Ioi 0) := by
      simp_rw [mul_assoc]; exact hint_t.const_mul (1 - Real.cos ⟪t, z⟫)
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (mul_nonneg hcos (Real.exp_pos _).le) (Real.rpow_nonneg hu.le _)
    have heq_int :
        (∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2) * u ^ (s - 1)) =
          Real.Gamma s * ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) := by
      simp_rw [mul_assoc, integral_const_mul, hgamma_t]; ring
    dsimp only [Φ]
    rw [← ofReal_integral_eq_lintegral_ofReal hmul_int hnn, heq_int]
  have hswap :
      (∫⁻ t : EuclideanSpace ℝ (Fin d), ∫⁻ u in Set.Ioi (0 : ℝ), Φ t u) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ t : EuclideanSpace ℝ (Fin d), Φ t u :=
    lintegral_lintegral_swap hΦ_meas.aemeasurable
  have hrhs :
      (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ t : EuclideanSpace ℝ (Fin d), Φ t u) =
        ENNReal.ofReal (Real.pi ^ s * ‖z‖) := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫⁻ t : EuclideanSpace ℝ (Fin d), Φ t u) =
          ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) *
            ENNReal.ofReal (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-‖z‖ ^ 2 / (4 * u)))) := by
      intro u (hu : 0 < u)
      obtain ⟨hint_t, hval_t⟩ := integrable_and_integral_one_sub_cos_mul_exp z hu
      have hmeas_t : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
          (1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) :=
        (continuous_const.sub (Real.continuous_cos.comp
          (continuous_id.inner continuous_const))).measurable.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
      have hfactor : ∀ t : EuclideanSpace ℝ (Fin d),
          Φ t u = ENNReal.ofReal (u ^ (s - 1)) *
            ENNReal.ofReal ((1 - Real.cos ⟪t, z⟫) * Real.exp (-u * ‖t‖ ^ 2)) := fun t ↦ by
        dsimp only [Φ]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), mul_comm (u ^ (s - 1))]
      simp_rw [hfactor]
      rw [lintegral_const_mul _ hmeas_t.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun t ↦
          mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le),
        hval_t, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
      congr 1
      rw [Real.div_rpow Real.pi_pos.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le]
      have hpow_u : u ^ (s - 1) * u ^ (-((d : ℝ) / 2)) = u ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hu]; congr 1; dsimp [s]; ring
      rw [show u ^ (s - 1) * (Real.pi ^ ((d : ℝ) / 2) * u ^ (-((d : ℝ) / 2)) *
            (1 - Real.exp (-‖z‖ ^ 2 / (4 * u)))) =
          Real.pi ^ ((d : ℝ) / 2) * ((u ^ (s - 1) * u ^ (-((d : ℝ) / 2))) *
            (1 - Real.exp (-‖z‖ ^ 2 / (4 * u)))) by ring, hpow_u]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hm_u : Measurable (fun u : ℝ ↦
        ENNReal.ofReal (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-‖z‖ ^ 2 / (4 * u))))) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (-1 / 2 : ℝ)).mul
        (measurable_const.sub (Real.continuous_exp.measurable.comp
          (measurable_const.div (measurable_const.mul measurable_id)))))
    rw [lintegral_const_mul _ hm_u,
      lintegral_one_sub_exp_mul_rpow_neg_half (‖z‖ ^ 2) (sq_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _), Real.sqrt_sq (norm_nonneg z)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add Real.pi_pos,
      show (d : ℝ) / 2 + 1 / 2 = s by dsimp [s]; ring]
  rw [hlhs, hswap, hrhs]

/-- Integrability of the Székely--Rizzo Fourier kernel
$t \mapsto (1 - \cos\langle t, z\rangle) / \|t\|^{d+1}$ on `EuclideanSpace ℝ (Fin d)` for
positive dimension `d`. -/
theorem integrable_one_sub_cos_inner_div_norm_pow {d : ℕ} [NeZero d]
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ (1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) := by
  let s : ℝ := ((d : ℝ) + 1) / 2
  have hGamma_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by positivity)
  have hm : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      Real.Gamma s * ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1))) :=
    measurable_const.mul ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_id.inner continuous_const))).measurable.div
      (continuous_norm.pow (d + 1)).measurable)
  have hnn : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] fun t ↦
      Real.Gamma s * ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) :=
    Filter.Eventually.of_forall fun t ↦ mul_nonneg hGamma_pos.le
      (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _))
  have hint := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnn).mp
    (by rw [lintegral_one_sub_cos_inner_div_norm_pow z]; exact ENNReal.ofReal_ne_top)
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hGamma_pos.ne')
    (f := fun t : EuclideanSpace ℝ (Fin d) ↦ (1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1))).mp hint

/-- Székely--Rizzo's Euclidean norm Fourier identity (proved without polar coordinates via Gamma,
Tonelli, and Gaussian Fourier transform):
$\int_{\mathbb{R}^d} \frac{1 - \cos\langle t, z\rangle}{\|t\|^{d+1}}\,\mathrm{d}t =
\frac{\pi^{(d+1)/2}}{\Gamma((d+1)/2)} \|z\|$. -/
theorem integral_one_sub_cos_inner_div_norm_pow {d : ℕ} [NeZero d]
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫ t : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) =
      Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) * ‖z‖ := by
  let s : ℝ := ((d : ℝ) + 1) / 2
  have hGamma_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by positivity)
  have hnn : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] fun t ↦
      Real.Gamma s * ((1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) :=
    Filter.Eventually.of_forall fun t ↦ mul_nonneg hGamma_pos.le
      (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _))
  have hint := (integrable_one_sub_cos_inner_div_norm_pow z).const_mul (Real.Gamma s)
  have heq := congrArg ENNReal.toReal (show
      ENNReal.ofReal (Real.Gamma s * ∫ t : EuclideanSpace ℝ (Fin d),
        (1 - Real.cos ⟪t, z⟫) / ‖t‖ ^ (d + 1)) = ENNReal.ofReal (Real.pi ^ s * ‖z‖) by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint hnn,
      lintegral_one_sub_cos_inner_div_norm_pow z])
  rw [ENNReal.toReal_ofReal (mul_nonneg hGamma_pos.le (integral_nonneg fun _ ↦
        div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _))),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (norm_nonneg z))]
    at heq
  field_simp [hGamma_pos.ne']; linarith

private lemma one_sub_re_charFun_mul_conj {d : ℕ}
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (t : EuclideanSpace ℝ (Fin d)) :
    1 - (charFun α t * starRingEnd ℂ (charFun β t)).re =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 - Real.cos ⟪t, p.1 - p.2⟫) ∂(α.prod β) := by
  have hconj : starRingEnd ℂ (charFun β t) =
      ∫ y : EuclideanSpace ℝ (Fin d), Complex.exp (-⟪y, t⟫ * Complex.I) ∂β := by
    rw [charFun_apply, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  have hprod : charFun α t * starRingEnd ℂ (charFun β t) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Complex.exp (⟪p.1 - p.2, t⟫ * Complex.I) ∂(α.prod β) := by
    rw [charFun_apply, hconj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [← Complex.exp_add, inner_sub_left]; push_cast; ring_nf
  have hint_exp : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪p.1 - p.2, t⟫ * Complex.I)) (α.prod β) :=
    Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_fst.sub continuous_snd).inner continuous_const)).mul
      continuous_const)).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [show (⟪p.1 - p.2, t⟫ : ℂ) * Complex.I = ((⟪p.1 - p.2, t⟫ : ℝ) : ℂ) * Complex.I by rfl,
        Complex.norm_exp_ofReal_mul_I])
  have hre : (charFun α t * starRingEnd ℂ (charFun β t)).re =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.cos ⟪t, p.1 - p.2⟫ ∂(α.prod β) := by
    rw [hprod, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Complex.reCLM_apply]; rw [Complex.exp_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, Real.exp_zero, one_mul, mul_one, Complex.mul_im, add_zero,
      real_inner_comm t]
  have hint_cos : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.cos ⟪t, p.1 - p.2⟫) (α.prod β) :=
    Integrable.of_bound (Real.continuous_cos.comp
      (continuous_const.inner (continuous_fst.sub continuous_snd))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 : ℝ) ∂(α.prod β) := by simp
  rw [hre]; conv_lhs => rw [h1]; rw [← integral_sub (integrable_const (1 : ℝ)) hint_cos]

private lemma integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow {d : ℕ} [NeZero d]
    {α β : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : Integrable (fun x ↦ ‖x‖) α) (hβ : Integrable (fun y ↦ ‖y‖) β) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        (1 - (charFun α t * starRingEnd ℂ (charFun β t)).re) / ‖t‖ ^ (d + 1)) ∧
      (∫ t : EuclideanSpace ℝ (Fin d),
          (1 - (charFun α t * starRingEnd ℂ (charFun β t)).re) / ‖t‖ ^ (d + 1)) =
        Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.1 - p.2‖ ∂(α.prod β) := by
  let C : ℝ := Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    (1 - (charFun α t * starRingEnd ℂ (charFun β t)).re) / ‖t‖ ^ (d + 1)
  have hG_meas : Measurable G :=
    (continuous_const.sub (Complex.continuous_re.comp
      (continuous_charFun.mul (Complex.continuous_conj.comp continuous_charFun)))).measurable.div
      ((continuous_norm.pow (d + 1)).measurable)
  have hG_nn : ∀ t : EuclideanSpace ℝ (Fin d), 0 ≤ G t := fun t ↦ by
    dsimp only [G]; rw [one_sub_re_charFun_mul_conj α β t]
    exact div_nonneg (integral_nonneg fun p ↦ sub_nonneg.mpr (Real.cos_le_one _))
      (pow_nonneg (norm_nonneg _) _)
  let Ψ : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun t p ↦
    ENNReal.ofReal ((1 - Real.cos ⟪t, p.1 - p.2⟫) / ‖t‖ ^ (d + 1))
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hnum : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        1 - Real.cos ⟪q.1, q.2.1 - q.2.2⟫) :=
      continuous_const.sub (Real.continuous_cos.comp
        (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd))))
    exact hnum.measurable.div ((continuous_norm.comp continuous_fst).pow (d + 1)).measurable
  have hlhs :
      (∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (G t)) =
        ∫⁻ t : EuclideanSpace ℝ (Fin d),
          ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Ψ t p ∂(α.prod β) := by
    refine lintegral_congr fun t ↦ ?_
    have hint_p : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 - Real.cos ⟪t, p.1 - p.2⟫) / ‖t‖ ^ (d + 1)) (α.prod β) := by
      refine Integrable.of_bound ?_ (2 / ‖t‖ ^ (d + 1)) (Filter.Eventually.of_forall fun p ↦ ?_)
      · exact ((continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.inner (continuous_fst.sub continuous_snd)))).div_const
          (‖t‖ ^ (d + 1))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos ⟪t, p.1 - p.2⟫])
          (pow_nonneg (norm_nonneg _) _)
    have heq_p :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 - Real.cos ⟪t, p.1 - p.2⟫) / ‖t‖ ^ (d + 1) ∂(α.prod β)) = G t := by
      rw [integral_div, ← one_sub_re_charFun_mul_conj α β t]
    dsimp only [Ψ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p (Filter.Eventually.of_forall fun p ↦
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _)), heq_p]
  have hlint : (∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (G t)) =
      ENNReal.ofReal (C * ∫ p, ‖p.1 - p.2‖ ∂(α.prod β)) := by
    rw [hlhs, lintegral_lintegral_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := α.prod β) hΨ_meas.aemeasurable]
    have hinner : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫⁻ t : EuclideanSpace ℝ (Fin d), Ψ t p) = ENNReal.ofReal (C * ‖p.1 - p.2‖) := fun p ↦ by
      dsimp only [Ψ]
      rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_one_sub_cos_inner_div_norm_pow (p.1 - p.2))
          (Filter.Eventually.of_forall fun t ↦
            div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _)),
        integral_one_sub_cos_inner_div_norm_pow (p.1 - p.2)]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sub_prod hα hβ).const_mul C)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC_nonneg (norm_nonneg _)),
      integral_const_mul]
  have hG_int : Integrable G := (lintegral_ofReal_ne_top_iff_integrable
    hG_meas.aestronglyMeasurable (Filter.Eventually.of_forall hG_nn)).mp
    (by rw [hlint]; exact ENNReal.ofReal_ne_top)
  refine ⟨hG_int, ?_⟩
  have htoReal := congrArg ENNReal.toReal (show ENNReal.ofReal (∫ t, G t) =
      ENNReal.ofReal (C * ∫ p, ‖p.1 - p.2‖ ∂(α.prod β)) by
    rw [ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nn), hlint])
  rwa [ENNReal.toReal_ofReal (integral_nonneg hG_nn),
    ENNReal.toReal_ofReal (mul_nonneg hC_nonneg (integral_nonneg fun _ ↦ norm_nonneg _))]
    at htoReal

private lemma norm_sub_charFun_sq_div_eq {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1)) =
      fun t : EuclideanSpace ℝ (Fin d) ↦
        (2 * ((1 - (charFun μ t * starRingEnd ℂ (charFun ν t)).re) / ‖t‖ ^ (d + 1)) -
          (1 - (charFun μ t * starRingEnd ℂ (charFun μ t)).re) / ‖t‖ ^ (d + 1)) -
          (1 - (charFun ν t * starRingEnd ℂ (charFun ν t)).re) / ‖t‖ ^ (d + 1) := by
  ext t
  have hsq : ‖charFun μ t - charFun ν t‖ ^ 2 =
      2 * (1 - (charFun μ t * starRingEnd ℂ (charFun ν t)).re) -
        (1 - (charFun μ t * starRingEnd ℂ (charFun μ t)).re) -
        (1 - (charFun ν t * starRingEnd ℂ (charFun ν t)).re) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hsq]; ring

/-- Global integrability of the weighted characteristic-function discrepancy
$t \mapsto \|\varphi_\mu(t) - \varphi_\nu(t)\|^2 / \|t\|^{d+1}$ for finite-first-moment
probability measures on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem integrable_norm_sub_charFun_div_norm_pow {d : ℕ} [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun y ↦ ‖y‖) ν) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1)) := by
  have hμν := (integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hμ hν).1
  have hμμ := (integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hμ hμ).1
  have hνν := (integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hν hν).1
  rw [norm_sub_charFun_sq_div_eq μ ν]
  exact ((hμν.const_mul 2).sub hμμ).sub hνν

/-- Székely--Rizzo's Proposition 1 Fourier representation of `Statistics.measureEnergyDistanceSq`
on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`):
$\mathcal{E}^2(\mu, \nu) = \frac{\Gamma((d+1)/2)}{\pi^{(d+1)/2}}
\int_{\mathbb{R}^d} \frac{\|\varphi_\mu(t) - \varphi_\nu(t)\|^2}{\|t\|^{d+1}}\,\mathrm{d}t$. -/
theorem measureEnergyDistanceSq_eq_fourier {d : ℕ} [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun y ↦ ‖y‖) ν) :
    measureEnergyDistanceSq μ ν =
      Real.Gamma (((d : ℝ) + 1) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
        ∫ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1) := by
  obtain ⟨hμν_int, hμν_val⟩ :=
    integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hμ hν
  obtain ⟨hμμ_int, hμμ_val⟩ :=
    integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hμ hμ
  obtain ⟨hνν_int, hνν_val⟩ :=
    integrable_and_integral_one_sub_re_charFun_mul_conj_div_norm_pow hν hν
  have hsub12 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      2 * ((1 - (charFun μ t * starRingEnd ℂ (charFun ν t)).re) / ‖t‖ ^ (d + 1)) -
        (1 - (charFun μ t * starRingEnd ℂ (charFun μ t)).re) / ‖t‖ ^ (d + 1)) :=
    (hμν_int.const_mul 2).sub hμμ_int
  rw [norm_sub_charFun_sq_div_eq μ ν, integral_sub hsub12 hνν_int,
    integral_sub (hμν_int.const_mul 2) hμμ_int, integral_const_mul,
    hμν_val, hμμ_val, hνν_val, measureEnergyDistanceSq_def]
  have hGamma_ne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_ne : Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [Real.rpow_neg Real.pi_pos.le]
  field_simp [hGamma_ne, hpi_ne]

end FourierRepresentation

/-! ### Nonnegativity, Exact Zero Characterization, and Witnesses -/

section MetricAndWitnesses

/-- Unconditional nonnegativity of `Statistics.measureEnergyDistanceSq` for all integrable
probability measures on `EuclideanSpace ℝ (Fin d)` across every dimension `d : ℕ`. -/
theorem measureEnergyDistanceSq_nonneg {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    0 ≤ measureEnergyDistanceSq μ ν := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ α β : Measure (EuclideanSpace ℝ (Fin 0)),
        (∫ p : EuclideanSpace ℝ (Fin 0) × _, ‖p.1 - p.2‖ ∂(α.prod β)) = 0 := fun _ _ ↦
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ by
        simp [Subsingleton.elim p.1 p.2])
    rw [measureEnergyDistanceSq_def, hzero μ ν, hzero μ μ, hzero ν ν]; norm_num
  · have : NeZero d := ⟨hd⟩
    rw [measureEnergyDistanceSq_eq_fourier hμ.norm hν.norm]
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.rpow_nonneg Real.pi_pos.le _))
      (integral_nonneg fun t ↦ div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))

/-- Exact equality characterization of `Statistics.measureEnergyDistanceSq` on
`EuclideanSpace ℝ (Fin d)` for every dimension `d : ℕ`: for integrable probability measures
`μ` and `ν`, `measureEnergyDistanceSq μ ν = 0 ↔ μ = ν`. -/
theorem measureEnergyDistanceSq_eq_zero_iff {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    measureEnergyDistanceSq μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    rcases eq_or_ne d 0 with rfl | hd
    · ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | hs
      · simp
      · obtain ⟨x, hx⟩ := hs
        have hsu : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ by rwa [Subsingleton.elim y x]
        rw [hsu, measure_univ, measure_univ]
    · have : NeZero d := ⟨hd⟩
      rw [measureEnergyDistanceSq_eq_fourier hμ.norm hν.norm] at hzero
      have hcoef : 0 < Real.Gamma (((d : ℝ) + 1) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) :=
        mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
      have hint_zero :
          ∫ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hcoef.ne'
      have hae : ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume,
          ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1) = 0 :=
        (integral_eq_zero_iff_of_nonneg
          (fun t ↦ div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
          (integrable_norm_sub_charFun_div_norm_pow hμ.norm hν.norm)).mp hint_zero
      have hcont : ContinuousOn
          (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖charFun μ t - charFun ν t‖ ^ 2 / ‖t‖ ^ (d + 1))
          {t : EuclideanSpace ℝ (Fin d) | t ≠ 0} :=
        ContinuousOn.div (((continuous_charFun.sub continuous_charFun).norm).pow 2).continuousOn
          ((continuous_norm.pow (d + 1)).continuousOn)
          fun _ ht ↦ pow_ne_zero (d + 1) (norm_ne_zero_iff.mpr ht)
      have heq_on := Measure.eqOn_open_of_ae_eq (hae.filter_mono ae_restrict_le)
        isOpen_ne hcont continuousOn_const
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      by_cases ht : t = 0
      · subst ht; simp [charFun_zero]
      · have hnorm : ‖charFun μ t - charFun ν t‖ = 0 := sq_eq_zero_iff.mp
          ((div_eq_zero_iff.mp (heq_on ht)).resolve_right
            (pow_ne_zero (d + 1) (norm_ne_zero_iff.mpr ht)))
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hμν; rw [hμν, measureEnergyDistanceSq_self]

private lemma norm_euclideanTwo_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖WithLp.toLp (2 : ENNReal) ![a₁, b₁] - WithLp.toLp (2 : ENNReal) ![a₂, b₂]‖ =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete non-degenerate witness separating two distinct Dirac laws `δ_0` and `δ_{(1, 0)}` on
`EuclideanSpace ℝ (Fin 2)` with exact squared Energy Distance `2`. -/
theorem exists_nontrivial_measureEnergyDistanceSq_dirac :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable id μ ∧ Integrable id ν ∧
      measureEnergyDistanceSq μ ν = 2 ∧
      0 < measureEnergyDistanceSq μ ν ∧ μ ≠ ν := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnorm : ‖x - y‖ = 1 := by rw [norm_euclideanTwo_sub]; norm_num
  have hxy : x ≠ y := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [x, y] at h0
  have hne : Measure.dirac x ≠ Measure.dirac y := fun h ↦ by
    have h1 := congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ρ {x}) h
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hxy] at h1
  have hval : measureEnergyDistanceSq (Measure.dirac x) (Measure.dirac y) = 2 := by
    rw [measureEnergyDistanceSq_dirac_dirac, hnorm, mul_one]
  exact ⟨Measure.dirac x, Measure.dirac y, inferInstance, inferInstance,
    integrable_dirac (by simp), integrable_dirac (by simp), hval, by rw [hval]; norm_num, hne⟩

/-- Concrete non-degenerate witness separating two discrete binary uniform laws
`{(0, 0), (1, 0)}` and `{(0, 0), (0, 1)}` on `EuclideanSpace ℝ (Fin 2)` via
`TauCeti.Probability.empiricalMeasureOfFintype`, attaining exact squared Energy Distance
`√2 / 2`. -/
theorem exists_nontrivial_measureEnergyDistanceSq_empirical :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable id μ ∧ Integrable id ν ∧
      measureEnergyDistanceSq μ ν = Real.sqrt 2 / 2 ∧
      0 < measureEnergyDistanceSq μ ν ∧ μ ≠ ν := by
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![q0, q1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![q0, q2]
  let μ := (TauCeti.Probability.empiricalMeasureOfFintype u : Measure (EuclideanSpace ℝ (Fin 2)))
  let ν := (TauCeti.Probability.empiricalMeasureOfFintype v : Measure (EuclideanSpace ℝ (Fin 2)))
  have hint_emp : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Integrable id (TauCeti.Probability.empiricalMeasureOfFintype w :
        Measure (EuclideanSpace ℝ (Fin 2))) := fun w ↦ by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    exact integrable_finsetSum_measure.mpr fun _ _ ↦ (integrable_dirac (by simp)).smul_measure
      (by simp)
  have h01 : ‖q0 - q1‖ = 1 := by rw [norm_euclideanTwo_sub]; norm_num
  have h02 : ‖q0 - q2‖ = 1 := by rw [norm_euclideanTwo_sub]; norm_num
  have h12 : ‖q1 - q2‖ = Real.sqrt 2 := by rw [norm_euclideanTwo_sub]; norm_num
  have hval : measureEnergyDistanceSq μ ν = Real.sqrt 2 / 2 := by
    rw [measureEnergyDistanceSq_empiricalMeasureOfFintype u v, energyDistanceSq_def]
    simp only [u, v, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
      norm_sub_rev q1 q0, norm_sub_rev q2 q0, h01, h02, h12]
    ring
  refine ⟨μ, ν, inferInstance, inferInstance, hint_emp u, hint_emp v, hval,
    by rw [hval]; positivity, fun heq ↦ ?_⟩
  have hzero : measureEnergyDistanceSq μ ν = 0 := by rw [heq, measureEnergyDistanceSq_self]
  linarith [Real.sqrt_pos.mpr zero_lt_two]

end MetricAndWitnesses

end Statistics
