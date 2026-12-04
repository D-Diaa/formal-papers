module

public import PaperLib.Probability.Concentration.Symmetrization.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.Probability.Distributions.Exponential.PDF
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import PaperLib.Probability.Density.Convolution
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.HasLaw

/-!
# Exponential and Geometric Symmetrization Deconvolution

This module develops continuous exponential and discrete geometric convolution and deconvolution
identities for independent symmetrizers, together with hazard-rate, Rényi power, Shannon/Boltzmann
entropy, second-moment comparisons, and exponential/geometric rigidity characterizations.

## Main definitions

- `PaperLib.ProbabilityTheory.expSymmConvDensity`: convolution density
  $z \mapsto \int_{-\infty}^z e^{-(z - y)} f_Y(y)\,\mathrm{d}y$ of a real density $f_Y$ with the
  unit-rate exponential law.

## Main results

### Continuous exponential convolution and deconvolution
- `PaperLib.ProbabilityTheory.expSymmConvDensity_def`,
  `PaperLib.ProbabilityTheory.continuous_expSymmConvDensity`,
  `PaperLib.ProbabilityTheory.hasLaw_add_expSymmConvDensity`,
  `PaperLib.ProbabilityTheory.expSymmConvDensity_neg`,
  `PaperLib.ProbabilityTheory.ae_hasDerivAt_expSymmConvDensity`,
  `PaperLib.ProbabilityTheory.ae_add_neg_eq_two_mul_expSymmConvDensity`,
  `PaperLib.ProbabilityTheory.expSymmConvDensity_pos`: unfolding, continuity, pushforward law of
  $X + Y$, reflection symmetry, a.e. differentiability, folding identity
  $f_Y(z) + f_Y(-z) = 2 f_Z(z)$, and strict positivity.
- `PaperLib.ProbabilityTheory.two_mul_expSymmConvDensity_hazard_le_one`,
  `PaperLib.ProbabilityTheory.expSymm_lintegral_rpow_comparison`,
  `PaperLib.ProbabilityTheory.expSymm_boltzmann_comparison`,
  `PaperLib.ProbabilityTheory.expSymm_secondMoment_add_eq`,
  `PaperLib.ProbabilityTheory.evariance_eq_one_of_hasLaw_expMeasure`,
  `PaperLib.ProbabilityTheory.expSymm_evariance_add_eq`,
  `PaperLib.ProbabilityTheory.identDistrib_neg_of_two_mul_expSymmConvDensity_eq`: hazard-rate
  bound $\varphi(z) \le \int_z^\infty \varphi(t)\,\mathrm{d}t$ for $\varphi = 2 f_Z$, Rényi power
  and Boltzmann entropy comparisons, second-moment and `evariance` identities, and exponential
  rigidity `IdentDistrib Y (-X) P P`.

### Discrete geometric convolution and deconvolution
- `PaperLib.ProbabilityTheory.geomSymm_deconv_eq`,
  `PaperLib.ProbabilityTheory.geomSymm_fold_eq`,
  `PaperLib.ProbabilityTheory.geomSymm_psi_props`: discrete deconvolution recurrence
  $p f_Y(k) = f_Z(k) - q f_Z(k - 1)$, folded density $\psi(k) = f_Y(k + 1) + f_Y(-k)$, and
  positivity, unit mass, and discrete hazard-rate bound.
- `PaperLib.ProbabilityTheory.geomSymm_tsum_rpow_comparison`,
  `PaperLib.ProbabilityTheory.geomSymm_shannon_comparison`,
  `PaperLib.ProbabilityTheory.geomSymm_secondMoment_add_eq`,
  `PaperLib.ProbabilityTheory.identDistrib_neg_of_geomSymm_psi_eq`: discrete Rényi power
  comparison, Shannon entropy comparison, second-moment identity, and geometric rigidity
  `IdentDistrib Y (-X) P P`.

## References

- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  DOI: 10.1007/978-0-387-34675-5.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
- R. E. Barlow, A. W. Marshall, and F. Proschan, *Properties of Probability Distributions with
  Monotone Hazard Rate*, Ann. Math. Statist. 34 (1963), 375–389,
  DOI: 10.1214/aoms/1177704147.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control 2 (1959), 101–112, DOI: 10.1016/s0019-9958(59)90348-1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Shared algebraic and measure-folding helpers -/

private lemma rpow_div_add_le {u v a : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 1 ≤ a) :
    u ^ a / (u + v) ^ a ≤ u / (u + v) := by
  have hs : 0 < u + v := add_pos hu hv
  rw [← Real.div_rpow hu.le hs.le]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (div_pos hu hs) ((div_le_one hs).mpr (by linarith)) ha

private lemma div_add_le_rpow {u v a : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : a ≤ 1) :
    u / (u + v) ≤ u ^ a / (u + v) ^ a := by
  have hs : 0 < u + v := add_pos hu hv
  rw [← Real.div_rpow hu.le hs.le]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (div_pos hu hs) ((div_le_one hs).mpr (by linarith)) ha

private lemma ofReal_add_rpow_le {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha0 : 0 < a) (ha1 : a < 1) :
    ENNReal.ofReal (u + v) ^ a ≤ ENNReal.ofReal u ^ a + ENNReal.ofReal v ^ a := by
  rw [ENNReal.ofReal_rpow_of_nonneg hu ha0.le, ENNReal.ofReal_rpow_of_nonneg hv ha0.le,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu hv) ha0.le]
  refine ENNReal.ofReal_le_ofReal ?_ |>.trans ENNReal.ofReal_add_le
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [Real.zero_rpow ha0.ne']
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [Real.zero_rpow ha0.ne']
  have hs_pos : 0 < u + v := add_pos hu_pos hv_pos
  have hus := div_add_le_rpow hu_pos hv_pos ha1.le
  have hvs : v / (u + v) ≤ v ^ a / (u + v) ^ a := by
    simpa only [add_comm v u] using div_add_le_rpow hv_pos hu_pos ha1.le
  refine (one_le_div (Real.rpow_pos_of_pos hs_pos a)).mp ?_
  calc (1 : ℝ) = u / (u + v) + v / (u + v) := by field_simp [hs_pos.ne']
    _ ≤ u ^ a / (u + v) ^ a + v ^ a / (u + v) ^ a := add_le_add hus hvs
    _ = (u ^ a + v ^ a) / (u + v) ^ a := (add_div _ _ _).symm

private lemma rpow_add_le_ofReal_add {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha1 : 1 < a) :
    ENNReal.ofReal u ^ a + ENNReal.ofReal v ^ a ≤ ENNReal.ofReal (u + v) ^ a := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  rw [ENNReal.ofReal_rpow_of_nonneg hu ha0.le, ENNReal.ofReal_rpow_of_nonneg hv ha0.le,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu hv) ha0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hu a) (Real.rpow_nonneg hv a)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [Real.zero_rpow ha0.ne']
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [Real.zero_rpow ha0.ne']
  have hs_pos : 0 < u + v := add_pos hu_pos hv_pos
  have hus := rpow_div_add_le hu_pos hv_pos ha1.le
  have hvs : v ^ a / (u + v) ^ a ≤ v / (u + v) := by
    simpa only [add_comm v u] using rpow_div_add_le hv_pos hu_pos ha1.le
  refine (div_le_one (Real.rpow_pos_of_pos hs_pos a)).mp ?_
  calc (u ^ a + v ^ a) / (u + v) ^ a = u ^ a / (u + v) ^ a + v ^ a / (u + v) ^ a := add_div _ _ _
    _ ≤ u / (u + v) + v / (u + v) := add_le_add hus hvs
    _ = 1 := by field_simp [hs_pos.ne']

private lemma neg_mul_log_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -((u + v) * Real.log (u + v)) ≤ -(u * Real.log u) + -(v * Real.log v) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp
  have h1 : u * Real.log u ≤ u * Real.log (u + v) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos (by linarith)) hu
  have h2 : v * Real.log v ≤ v * Real.log (u + v) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hv_pos (by linarith)) hv
  linarith

private lemma lintegral_add_neg_Ioi {h : ℝ → ℝ≥0∞} (hh : AEMeasurable h volume) :
    ∫⁻ z, h z ∂volume = ∫⁻ z in Set.Ioi 0, (h z + h (-z)) := by
  have hsplit : ∫⁻ z, h z ∂volume = (∫⁻ z in Set.Iic 0, h z) + ∫⁻ z in Set.Ioi 0, h z := by
    simpa only [Set.compl_Iic] using (lintegral_add_compl h measurableSet_Iic).symm
  have hae_set : (Set.Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [show Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) = {0} by
        ext z; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt, Set.mem_singleton_iff]
        exact (le_antisymm_iff (a := z) (b := 0)).symm, measure_singleton]
    · rw [show Set.Iio (0 : ℝ) \ Set.Iic (0 : ℝ) = ∅ by
        ext z; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, not_le,
          Set.mem_empty_iff_false, iff_false]; exact fun hz ↦ lt_asymm hz.1 hz.2, measure_empty]
  have hiic : ∫⁻ z in Set.Iic (0 : ℝ), h z = ∫⁻ z in Set.Iio (0 : ℝ), h z :=
    Measure.restrict_congr_set hae_set ▸ rfl
  have hneg : ∫⁻ z in Set.Iio (0 : ℝ), h z = ∫⁻ z in Set.Ioi (0 : ℝ), h (-z) := by
    have hres : (volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)) =
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).map Neg.neg := by
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [Measure.restrict_map measurable_neg measurableSet_Iio,
        show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext z; simp]
    have hac_neg : ((volume : Measure ℝ).restrict (Set.Ioi 0)).map Neg.neg ≪ volume :=
      Measure.absolutelyContinuous_of_le
        ((Measure.map_mono Measure.restrict_le_self measurable_neg).trans_eq
          (Measure.map_neg_eq_self (volume : Measure ℝ)))
    rw [hres, lintegral_map' (hh.mono_ac hac_neg) measurable_neg.aemeasurable]
  rw [hsplit, hiic, hneg, add_comm,
    lintegral_add_left' (hh.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))]

/-! ### Part A: Continuous exponential convolution and deconvolution -/

/-- Convolution density of a real-valued density `fY` with the unit-rate exponential density,
defined at `z : ℝ` by `∫ y in Set.Iic z, Real.exp (-(z - y)) * fY y`. -/
def expSymmConvDensity (fY : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in Set.Iic z, Real.exp (-(z - y)) * fY y

/-- Unfolding identity for `PaperLib.ProbabilityTheory.expSymmConvDensity`. -/
theorem expSymmConvDensity_def (fY : ℝ → ℝ) (z : ℝ) :
    expSymmConvDensity fY z = ∫ y in Set.Iic z, Real.exp (-(z - y)) * fY y := by
  rfl

private lemma expSymmConvDensity_nonneg {fY : ℝ → ℝ} (hfY : ∀ y, 0 ≤ fY y) (z : ℝ) :
    0 ≤ expSymmConvDensity fY z :=
  integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (hfY y)

section ExponentialSymmetrization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

private lemma integrable_toReal_pdf {Y : Ω → ℝ} (hY : HasPDF Y P) :
    Integrable (fun y ↦ (pdf Y P volume y).toReal) volume := by
  have hmeas : Measurable fun y ↦ (pdf Y P volume y).toReal :=
    (measurable_pdf Y P volume).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hae_pdf : (fun y ↦ ENNReal.ofReal (pdf Y P volume y).toReal) =ᵐ[volume] pdf Y P volume :=
    pdf.ofReal_toReal_ae_eq
  have hnorm : (fun y ↦ ‖(pdf Y P volume y).toReal‖ₑ) =ᵐ[volume] pdf Y P volume := by
    filter_upwards [hae_pdf] with y hy
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, hy]
  change (∫⁻ y, ‖(pdf Y P volume y).toReal‖ₑ ∂volume) < ⊤
  rw [lintegral_congr_ae hnorm, pdf.lintegral_eq_measure_univ]
  exact measure_lt_top P univ

private lemma integrableOn_exp_mul_pdf_Iic {Y : Ω → ℝ} (hY : HasPDF Y P) (M : ℝ) :
    IntegrableOn (fun y ↦ Real.exp y * (pdf Y P volume y).toReal) (Set.Iic M) volume := by
  have hfY : Integrable (fun y ↦ (pdf Y P volume y).toReal) volume := integrable_toReal_pdf hY
  have hmeas : AEStronglyMeasurable (fun y ↦ Real.exp y * (pdf Y P volume y).toReal)
      (volume.restrict (Set.Iic M)) :=
    (Real.continuous_exp.measurable.mul
      (measurable_pdf Y P volume).ennreal_toReal).aestronglyMeasurable
  refine (hfY.const_mul (Real.exp M)).integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos y).le ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) ENNReal.toReal_nonneg

private lemma expSymmConvDensity_eq_exp_neg_mul {Y : Ω → ℝ} (hY : HasPDF Y P) (z : ℝ) :
    expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z =
      Real.exp (-z) *
        ((∫ y in Set.Iic 0, Real.exp y * (pdf Y P volume y).toReal) +
          ∫ y in (0 : ℝ)..z, Real.exp y * (pdf Y P volume y).toReal) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp y * (pdf Y P volume y).toReal
  have hmul : ∀ y : ℝ, Real.exp (-(z - y)) * (pdf Y P volume y).toReal = Real.exp (-z) * g y :=
    fun y ↦ by rw [show -(z - y) = -z + y by ring, Real.exp_add, mul_assoc]
  rw [expSymmConvDensity_def]
  simp_rw [hmul, integral_const_mul]
  congr 1
  rcases le_or_gt 0 z with hz | hz
  · have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) z = Set.Iic z :=
      Set.Iic_union_Ioc_eq_Iic hz
    have hint : IntegrableOn g (Set.Iic z) volume := integrableOn_exp_mul_pdf_Iic hY z
    rw [← hunion, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right)),
      intervalIntegral.integral_of_le hz]
  · have hunion : Set.Iic z ∪ Set.Ioc z (0 : ℝ) = Set.Iic (0 : ℝ) :=
      Set.Iic_union_Ioc_eq_Iic hz.le
    have hint : IntegrableOn g (Set.Iic 0) volume := integrableOn_exp_mul_pdf_Iic hY 0
    have h0 : ∫ y in Set.Iic (0 : ℝ), g y =
        (∫ y in Set.Iic z, g y) + ∫ y in Set.Ioc z (0 : ℝ), g y := by
      rw [← hunion]
      exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint.mono_set (hunion ▸ Set.subset_union_left))
        (hint.mono_set (hunion ▸ Set.subset_union_right))
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz.le]
    linarith

private lemma intervalIntegrable_exp_mul_pdf {Y : Ω → ℝ} (hY : HasPDF Y P) (a b : ℝ) :
    IntervalIntegrable (fun y ↦ Real.exp y * (pdf Y P volume y).toReal) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_exp_mul_pdf_Iic hY (max a b)).mono_set
    (Set.uIoc_subset_uIcc.trans fun _ hx ↦ hx.2)

/-- Continuity of the exponential symmetrization convolution density `expSymmConvDensity fY`
when `Y` admits a Lebesgue probability density function. -/
theorem continuous_expSymmConvDensity (hY : HasPDF Y P) :
    Continuous (expSymmConvDensity fun y ↦ (pdf Y P volume y).toReal) := by
  have hfun : expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) =
      fun z ↦ Real.exp (-z) *
        ((∫ y in Set.Iic 0, Real.exp y * (pdf Y P volume y).toReal) +
          ∫ y in (0 : ℝ)..z, Real.exp y * (pdf Y P volume y).toReal) :=
    funext (expSymmConvDensity_eq_exp_neg_mul hY)
  rw [hfun]
  exact (Real.continuous_exp.comp continuous_neg).mul
    (continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_exp_mul_pdf hY) 0))

private lemma hasLaw_add_expConvDensity (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hXY : IndepFun X Y P) :
    HasLaw (X + Y)
      (volume.withDensity fun z ↦
        ENNReal.ofReal (expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)) P := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  have hXm : AEMeasurable X P := hX.aemeasurable
  have hYm : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  refine ⟨hXm.add hYm, ?_⟩
  rw [hXY.map_add_eq_map_conv_map₀ hXm hYm, hX.map_eq]
  let gX : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-x) else 0
  have hgX_meas : Measurable gX :=
    (Real.continuous_exp.comp continuous_neg).measurable.ite measurableSet_Ici measurable_const
  have hPX : expMeasure 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gX x) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [exponentialPDF_eq]
    by_cases hx : 0 ≤ x <;> simp [gX, hx]
  have hfY_meas : Measurable fY := (measurable_pdf Y P volume).ennreal_toReal
  have hae_pdf : (fun y ↦ ENNReal.ofReal (fY y)) =ᵐ[volume] pdf Y P volume :=
    pdf.ofReal_toReal_ae_eq
  have hPY : P.map Y = volume.withDensity fun y ↦ ENNReal.ofReal (fY y) := by
    rw [map_eq_withDensity_pdf Y P volume]
    exact withDensity_congr_ae hae_pdf.symm
  rw [hPX, conv_withDensity_measure_eq hgX_meas.ennreal_ofReal.aemeasurable (P.map Y), hPY]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hgXz : Measurable fun y : ℝ ↦ ENNReal.ofReal (gX (z - y)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul volume hfY_meas.ennreal_ofReal hgXz]
  have hmul : ((fun x : ℝ ↦ ENNReal.ofReal (fY x)) * fun y : ℝ ↦ ENNReal.ofReal (gX (z - y))) =
      (Set.Iic z).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-(z - y)) * fY y)) := by
    ext y
    simp only [Pi.mul_apply]
    by_cases hy : y ≤ z
    · have hzy : 0 ≤ z - y := sub_nonneg.mpr hy
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hy), gX, hzy, ↓reduceIte]
      rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · have hzy : ¬ (0 ≤ z - y) := fun h ↦ hy (sub_nonneg.mp h)
      simp [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hy), gX, hzy]
  rw [hmul, lintegral_indicator measurableSet_Iic]
  have hint : IntegrableOn (fun y ↦ Real.exp (-(z - y)) * fY y) (Set.Iic z) volume := by
    refine (integrable_toReal_pdf hY).integrableOn.mono'
      (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).measurable.mul
        hfY_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hy)))
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)).symm

/-- Pushforward law of `X + Y` when `X` has unit-rate exponential law, `Y` admits a Lebesgue
density, and `Y` is an independent symmetrizer of `X`. -/
theorem hasLaw_add_expSymmConvDensity (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    HasLaw (X + Y)
      (volume.withDensity fun z ↦
        ENNReal.ofReal (expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)) P :=
  hasLaw_add_expConvDensity hX hY hSymm.indepFun

/-- Reflection symmetry `expSymmConvDensity fY (-z) = expSymmConvDensity fY z` for an independent
symmetrizer of a unit-rate exponential random variable. -/
theorem expSymmConvDensity_neg (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    ∀ z : ℝ,
      expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) (-z) =
        expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z := by
  let fZ : ℝ → ℝ := expSymmConvDensity fun y ↦ (pdf Y P volume y).toReal
  have hfZ_cont : Continuous fZ := continuous_expSymmConvDensity hY
  have hlaw := hasLaw_add_expSymmConvDensity hX hY hSymm
  have hmap_neg : (volume.withDensity fun z ↦ ENNReal.ofReal (fZ z)).map Neg.neg =
      volume.withDensity fun z ↦ ENNReal.ofReal (fZ (-z)) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' s) = s := by
      ext x
      simp
    have hres : (volume : Measure ℝ).restrict (Neg.neg ⁻¹' s) =
        ((volume : Measure ℝ).restrict s).map Neg.neg := by
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [Measure.restrict_map measurable_neg (measurable_neg hs), hpre]
    have hcomp_meas : Measurable (ENNReal.ofReal ∘ fZ) :=
      ENNReal.continuous_ofReal.measurable.comp hfZ_cont.measurable
    change (∫⁻ a, (ENNReal.ofReal ∘ fZ) a ∂(volume : Measure ℝ).restrict (Neg.neg ⁻¹' s)) = _
    rw [hres, lintegral_map hcomp_meas measurable_neg]
    rfl
  have hwd_eq : (volume.withDensity fun z ↦ ENNReal.ofReal (fZ (-z))) =
      volume.withDensity fun z ↦ ENNReal.ofReal (fZ z) := by
    rw [← hmap_neg, ← hlaw.map_eq, hSymm.map_neg_add_eq]
  have hae_enn : (fun z ↦ ENNReal.ofReal (fZ (-z))) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (fZ z) :=
    (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.continuous_ofReal.measurable.comp
        (hfZ_cont.comp continuous_neg).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp hfZ_cont.measurable).aemeasurable).mp hwd_eq
  have hae : (fun z ↦ fZ (-z)) =ᵐ[volume] fZ := by
    filter_upwards [hae_enn] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff
      (expSymmConvDensity_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (-z))
      (expSymmConvDensity_nonneg (fun _ ↦ ENNReal.toReal_nonneg) z)).mp hz
  exact fun z ↦ Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_univ
    (hfZ_cont.comp continuous_neg).continuousOn hfZ_cont.continuousOn (Set.mem_univ z)

/-- Lebesgue-almost-everywhere differentiability of `expSymmConvDensity fY`, with derivative
`fY z - expSymmConvDensity fY z`. -/
theorem ae_hasDerivAt_expSymmConvDensity (hY : HasPDF Y P) :
    ∀ᵐ z ∂volume,
      HasDerivAt (expSymmConvDensity fun y ↦ (pdf Y P volume y).toReal)
        ((pdf Y P volume z).toReal -
          expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z) z := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let g : ℝ → ℝ := fun y ↦ Real.exp y * fY y
  have hloc : LocallyIntegrable g volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact integrableOn_empty
    · exact (integrableOn_exp_mul_pdf_Iic hY (sSup K)).mono_set
        fun y hy ↦ le_csSup hK.bddAbove hy
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with z hz
  have hsum : HasDerivAt (fun x : ℝ ↦ (∫ y in Set.Iic 0, g y) + ∫ y in (0 : ℝ)..x, g y)
      (g z) z := (hz 0).const_add (∫ y in Set.Iic 0, g y)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have hprod := hexp.mul hsum
  have hcongr :
      ((fun x : ℝ ↦ Real.exp (-x)) *
        fun x : ℝ ↦ (∫ y in Set.Iic 0, g y) + ∫ y in (0 : ℝ)..x, g y) =
        expSymmConvDensity fY :=
    (funext (expSymmConvDensity_eq_exp_neg_mul hY)).symm
  rw [hcongr] at hprod
  refine hprod.congr_deriv ?_
  have h1 : -Real.exp (-z) * ((∫ y in Set.Iic 0, g y) + ∫ y in (0 : ℝ)..z, g y) =
      -expSymmConvDensity fY z := by
    rw [expSymmConvDensity_eq_exp_neg_mul hY z]
    ring
  have h2 : Real.exp (-z) * g z = fY z := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h1, h2]
  ring

/-- Folding identity `fY z + fY (-z) = 2 * expSymmConvDensity fY z` almost everywhere on `ℝ`. -/
theorem ae_add_neg_eq_two_mul_expSymmConvDensity (hX : HasLaw X (expMeasure 1) P)
    (hY : HasPDF Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ∀ᵐ z ∂volume,
      (pdf Y P volume z).toReal + (pdf Y P volume (-z)).toReal =
        2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let fZ : ℝ → ℝ := expSymmConvDensity fY
  have hderiv := ae_hasDerivAt_expSymmConvDensity hY
  have hderiv_neg : ∀ᵐ z ∂volume, HasDerivAt fZ (fY (-z) - fZ (-z)) (-z) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hderiv
  have heven := expSymmConvDensity_neg hX hY hSymm
  filter_upwards [hderiv, hderiv_neg] with z hz hzneg
  have hcomp : HasDerivAt (fun t : ℝ ↦ fZ (-t)) ((fY (-z) - fZ (-z)) * (-1)) z := by
    simpa only [Function.comp_def] using hzneg.comp z (hasDerivAt_neg z)
  have hfun : (fun t : ℝ ↦ fZ (-t)) = fZ := funext heven
  have heven_z : fZ (-z) = fZ z := heven z
  rw [hfun, heven_z] at hcomp
  change fY z + fY (-z) = 2 * fZ z
  linarith [hz.unique hcomp]

/-- Strict positivity `0 < expSymmConvDensity fY z` for all `z : ℝ`. -/
theorem expSymmConvDensity_pos (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    ∀ z : ℝ, 0 < expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let fZ : ℝ → ℝ := expSymmConvDensity fY
  have heven := expSymmConvDensity_neg hX hY hSymm
  have hle_of_le : ∀ {a b : ℝ}, a ≤ b → fZ b = 0 → fZ a = 0 := by
    intro a b hab hb
    have hmul : ∀ c y : ℝ, Real.exp (-(c - y)) * fY y = Real.exp (-c) * (Real.exp y * fY y) :=
      fun c y ↦ by rw [show -(c - y) = -c + y by ring, Real.exp_add, mul_assoc]
    have hgb : ∫ y in Set.Iic b, Real.exp y * fY y = 0 := by
      dsimp only [fZ] at hb
      rw [expSymmConvDensity_def] at hb
      simp_rw [hmul b, integral_const_mul] at hb
      exact (mul_eq_zero.mp hb).resolve_left (Real.exp_pos (-b)).ne'
    have hga : ∫ y in Set.Iic a, Real.exp y * fY y = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le
        ENNReal.toReal_nonneg)
      rw [← hgb]
      exact setIntegral_mono_set (integrableOn_exp_mul_pdf_Iic hY b)
        (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
        (Filter.Eventually.of_forall (Set.Iic_subset_Iic.mpr hab))
    dsimp only [fZ]
    rw [expSymmConvDensity_def]
    simp_rw [hmul a, integral_const_mul, hga, mul_zero]
  intro z
  by_contra hle
  push Not at hle
  have hz0 : fZ z = 0 :=
    le_antisymm hle (expSymmConvDensity_nonneg (fun _ ↦ ENNReal.toReal_nonneg) z)
  have hall0 : ∀ w : ℝ, fZ w = 0 := by
    rcases le_total 0 z with hz_nn | hz_np
    · intro w
      rcases le_total w z with hwz | hzw
      · exact hle_of_le hwz hz0
      · exact (heven w).symm.trans (hle_of_le (by linarith) hz0)
    · have hnz0 : fZ (-z) = 0 := (heven z).trans hz0
      intro w
      rcases le_total w (-z) with hwnz | hnzw
      · exact hle_of_le hwnz hnz0
      · exact (heven w).symm.trans (hle_of_le (by linarith) hnz0)
  have hlaw := hasLaw_add_expSymmConvDensity hX hY hSymm
  have h1 : (P.map (X + Y)) univ = 1 := measure_univ
  rw [hlaw.map_eq, withDensity_apply _ MeasurableSet.univ] at h1
  have hzero : (fun w : ℝ ↦ ENNReal.ofReal (fZ w)) = 0 := by
    ext w
    simp [hall0 w]
  change (∫⁻ w in Set.univ, ENNReal.ofReal (fZ w) ∂volume) = 1 at h1
  rw [hzero] at h1
  change (∫⁻ _ in Set.univ, (0 : ℝ≥0∞) ∂volume) = 1 at h1
  simp at h1

/-- Half-line regularity, normalization, and hazard-rate bound `φ z ≤ ∫ t in Set.Ioi z, φ t` for
`φ z = 2 * expSymmConvDensity fY z`. -/
theorem two_mul_expSymmConvDensity_hazard_le_one (hX : HasLaw X (expMeasure 1) P)
    (hY : HasPDF Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ContinuousOn (fun z ↦ 2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)
      (Set.Ici 0) ∧
      (∀ z ≥ 0, 0 ≤ 2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z) ∧
      IntegrableOn (fun z ↦ 2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)
        (Set.Ici 0) volume ∧
      (∫ z in Set.Ioi 0,
        2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z = 1) ∧
      (∀ z ≥ 0,
        2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z ≤
          ∫ t in Set.Ioi z,
            2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) t) := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let fZ : ℝ → ℝ := expSymmConvDensity fY
  let φ : ℝ → ℝ := fun z ↦ 2 * fZ z
  have hfZ_cont : Continuous fZ := continuous_expSymmConvDensity hY
  have hfZ_nn : ∀ z, 0 ≤ fZ z := expSymmConvDensity_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  have hfZ_even : ∀ z, fZ (-z) = fZ z := expSymmConvDensity_neg hX hY hSymm
  have hφ_cont : Continuous φ := continuous_const.mul hfZ_cont
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ mul_nonneg zero_le_two (hfZ_nn z)
  have hlaw := hasLaw_add_expSymmConvDensity hX hY hSymm
  have hfZ_int : Integrable fZ volume := by
    have hprob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (fZ z)) := by
      rw [← hlaw.map_eq]
      infer_instance
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl
      hfZ_cont.measurable.aemeasurable (Filter.Eventually.of_forall hfZ_nn)
  have hφ_int : Integrable φ volume := hfZ_int.const_mul 2
  have hφ_one : ∫ z in Set.Ioi 0, φ z = 1 := by
    have henn : ∫⁻ z, ENNReal.ofReal (fZ z) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlaw.map_eq,
        measure_univ]
    have hfold := lintegral_add_neg_Ioi (ENNReal.continuous_ofReal.measurable.comp
      hfZ_cont.measurable).aemeasurable
    change (∫⁻ z, (ENNReal.ofReal ∘ fZ) z ∂volume) = 1 at henn
    rw [hfold] at henn
    have heq : (fun z ↦ (ENNReal.ofReal ∘ fZ) z + (ENNReal.ofReal ∘ fZ) (-z)) =
        fun z ↦ ENNReal.ofReal (φ z) := by
      ext z
      simp only [Function.comp_apply]
      rw [hfZ_even z, ← ENNReal.ofReal_add (hfZ_nn z) (hfZ_nn z), ← two_mul]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ hφ_nn z), ← ENNReal.ofReal_one] at henn
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ hφ_nn z))
      zero_le_one).mp henn
  have hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t := by
    intro z _
    have hpt : ∀ t ∈ Set.Ioi z, Real.exp (-(t - z)) * φ z ≤ φ t := by
      intro t ht
      have hsub : ∫ y in Set.Iic z, Real.exp y * fY y ≤
          ∫ y in Set.Iic t, Real.exp y * fY y :=
        setIntegral_mono_set (integrableOn_exp_mul_pdf_Iic hY t)
          (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦
            mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
          (Filter.Eventually.of_forall (Set.Iic_subset_Iic.mpr ht.out.le))
      have hfz_le : Real.exp (-(t - z)) * fZ z ≤ fZ t := by
        dsimp only [fZ]
        rw [expSymmConvDensity_def fY z, expSymmConvDensity_def fY t]
        have hmul : ∀ c y : ℝ,
            Real.exp (-(c - y)) * fY y = Real.exp (-c) * (Real.exp y * fY y) :=
          fun c y ↦ by rw [show -(c - y) = -c + y by ring, Real.exp_add, mul_assoc]
        simp_rw [hmul z, hmul t, integral_const_mul]
        calc Real.exp (-(t - z)) * (Real.exp (-z) * ∫ y in Set.Iic z, Real.exp y * fY y)
            = Real.exp (-t) * ∫ y in Set.Iic z, Real.exp y * fY y := by
              rw [← mul_assoc, ← Real.exp_add, show -(t - z) + -z = -t by ring]
          _ ≤ Real.exp (-t) * ∫ y in Set.Iic t, Real.exp y * fY y :=
              mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-t)).le
      change Real.exp (-(t - z)) * (2 * fZ z) ≤ 2 * fZ t
      linarith
    have hcongr : (fun t : ℝ ↦ Real.exp (-(t - z)) * φ z) =
        fun t : ℝ ↦ (Real.exp z * φ z) * Real.exp (-t) := by
      ext t
      rw [show -(t - z) = z + -t by ring, Real.exp_add]
      ring
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t - z)) * φ z) (Set.Ioi z) volume := by
      rw [hcongr]
      exact (integrableOn_exp_neg_Ioi z).const_mul (Real.exp z * φ z)
    have hmono := setIntegral_mono_on hint_exp hφ_int.integrableOn measurableSet_Ioi hpt
    have heval : ∫ t in Set.Ioi z, Real.exp (-(t - z)) * φ z = φ z := by
      rw [hcongr, integral_const_mul, integral_exp_neg_Ioi z, mul_assoc (Real.exp z),
        mul_comm (φ z) (Real.exp (-z)), ← mul_assoc (Real.exp z), ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨hφ_cont.continuousOn, fun z _ ↦ hφ_nn z, hφ_int.integrableOn, hφ_one, hφ_haz⟩

/-- Rényi power comparison between `φ z = 2 * expSymmConvDensity fY z` on `(0, ∞)` and `fY` on
`ℝ`: for `0 < a < 1`, `∫⁻ z in Ioi 0, φ(z)^a ≤ ∫⁻ z, fY(z)^a`; for `1 < a`, the reverse
inequality holds. -/
theorem expSymm_lintegral_rpow_comparison (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) (a : ℝ) :
    (0 < a → a < 1 →
      ∫⁻ z in Set.Ioi 0,
        ENNReal.ofReal (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z) ^ a ≤
      ∫⁻ z, ENNReal.ofReal (pdf Y P volume z).toReal ^ a) ∧
    (1 < a →
      ∫⁻ z, ENNReal.ofReal (pdf Y P volume z).toReal ^ a ≤
      ∫⁻ z in Set.Ioi 0,
        ENNReal.ofReal (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z) ^ a) := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  have hfY_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (fY z) ^ a) volume :=
    ((measurable_pdf Y P volume).ennreal_toReal.ennreal_ofReal.pow_const a).aemeasurable
  have hac_res : (volume : Measure ℝ).restrict (Set.Ioi 0) ≪ volume :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hae := ae_add_neg_eq_two_mul_expSymmConvDensity hX hY hSymm
  have hfold : ∫⁻ z, ENNReal.ofReal (fY z) ^ a ∂volume =
      ∫⁻ z in Set.Ioi 0, (ENNReal.ofReal (fY z) ^ a + ENNReal.ofReal (fY (-z)) ^ a) :=
    lintegral_add_neg_Ioi hfY_meas
  refine ⟨fun ha0 ha1 ↦ ?_, fun ha1 ↦ ?_⟩
  · rw [hfold]
    refine setLIntegral_mono_ae
      ((hfY_meas.mono_ac hac_res).add
        ((hfY_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving).mono_ac
          hac_res)) ?_
    filter_upwards [hae] with z hz _
    rw [← hz]
    exact ofReal_add_rpow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha0 ha1
  · rw [hfold]
    refine setLIntegral_mono_ae
      (((continuous_expSymmConvDensity hY).measurable.const_mul
        2).ennreal_ofReal.pow_const a |>.aemeasurable.mono_ac hac_res) ?_
    filter_upwards [hae] with z hz _
    rw [← hz]
    exact rpow_add_le_ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha1

/-- Boltzmann entropy comparison: the half-line differential Shannon entropy of
`φ z = 2 * expSymmConvDensity fY z` is at most `-TauCeti.boltzmannEntropy volume (P.map Y)`. -/
theorem expSymm_boltzmann_comparison (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    ((∫⁻ z in Set.Ioi 0,
      ENNReal.ofReal
        (-(2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z *
          Real.log (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z))) :
      ℝ≥0∞) : EReal) ≤
      -TauCeti.boltzmannEntropy volume (P.map Y) := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let φ : ℝ → ℝ := fun z ↦ 2 * expSymmConvDensity fY z
  have hY_inst : HasPDF Y P := hY
  have hhaz := two_mul_expSymmConvDensity_hazard_le_one hX hY hSymm
  have hφ_le1 : ∀ z : ℝ, φ z ≤ 1 := by
    have hnonneg : ∀ z ≥ 0, φ z ≤ 1 := fun z hz ↦ by
      have h1 := hhaz.2.2.2.2 z hz
      have h2 : ∫ t in Set.Ioi z, φ t ≤ ∫ t in Set.Ioi 0, φ t :=
        setIntegral_mono_set (hhaz.2.2.1.mono_set Set.Ioi_subset_Ici_self)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hhaz.2.1 t ht.out.le)
          (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hz))
      linarith [hhaz.2.2.2.1]
    intro z
    rcases le_total 0 z with hz | hz
    · exact hnonneg z hz
    · have hneg : φ z = φ (-z) :=
        congrArg (2 * ·) (expSymmConvDensity_neg hX hY hSymm z).symm
      rw [hneg]
      exact hnonneg (-z) (neg_nonneg.mpr hz)
  have hae := ae_add_neg_eq_two_mul_expSymmConvDensity hX hY hSymm
  have hfY_le1 : ∀ᵐ z ∂volume, fY z ≤ 1 := by
    filter_upwards [hae] with z hz
    have h1 : fY z ≤ φ z := by
      have hnn : 0 ≤ fY (-z) := ENNReal.toReal_nonneg
      change fY z + fY (-z) = φ z at hz
      linarith
    exact h1.trans (hφ_le1 z)
  have hpos_zero : ∫⁻ z, ENNReal.ofReal (fY z * Real.log (fY z)) ∂volume = 0 :=
    lintegral_eq_zero_of_ae_eq_zero
      (hfY_le1.mono fun _ hz ↦ ENNReal.ofReal_eq_zero.mpr
        (Real.mul_log_nonpos ENNReal.toReal_nonneg hz))
  have hboltz : TauCeti.boltzmannEntropy volume (P.map Y) =
      -((∫⁻ z, ENNReal.ofReal (-(fY z * Real.log (fY z))) ∂volume : ℝ≥0∞) : EReal) := by
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous HasPDF.absolutelyContinuous]
    have hpot : TauCeti.potentialEnergy
        (fun z ↦ ((P.map Y).rnDeriv volume z).toReal *
          Real.log ((P.map Y).rnDeriv volume z).toReal) volume =
        TauCeti.potentialEnergy (fun z ↦ fY z * Real.log (fY z)) volume := rfl
    rw [hpot, TauCeti.potentialEnergy_of_lintegral_ne_top (by simp [hpos_zero]), hpos_zero]
    simp
  rw [hboltz, neg_neg, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hfY_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (-(fY z * Real.log (fY z)))) volume :=
    ((measurable_pdf Y P volume).ennreal_toReal.mul
      (measurable_pdf Y P volume).ennreal_toReal.log).neg.ennreal_ofReal.aemeasurable
  have hac_res : (volume : Measure ℝ).restrict (Set.Ioi 0) ≪ volume :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  rw [lintegral_add_neg_Ioi hfY_meas]
  refine setLIntegral_mono_ae
    ((hfY_meas.mono_ac hac_res).add
      ((hfY_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving).mono_ac
        hac_res)) ?_
  filter_upwards [hae] with z hz _
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  dsimp only [φ, fY]
  rw [← hz]
  exact neg_mul_log_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma lintegral_enorm_sq_add_eq (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    ∫⁻ ω, ‖X ω + Y ω‖ₑ ^ 2 ∂P =
      ∫⁻ z in Set.Ioi 0,
        ENNReal.ofReal
          (z ^ 2 * (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)) := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let fZ : ℝ → ℝ := expSymmConvDensity fY
  have hfZ_cont : Continuous fZ := continuous_expSymmConvDensity hY
  have hfZ_nn : ∀ z, 0 ≤ fZ z := expSymmConvDensity_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  have hlaw := hasLaw_add_expSymmConvDensity hX hY hSymm
  have hen : Measurable fun z : ℝ ↦ ‖z‖ₑ ^ 2 := by fun_prop
  change (∫⁻ ω, (fun z : ℝ ↦ ‖z‖ₑ ^ 2) ((X + Y) ω) ∂P) = _
  rw [← lintegral_map' hen.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  have hcomp_meas : Measurable (ENNReal.ofReal ∘ fZ) :=
    ENNReal.continuous_ofReal.measurable.comp hfZ_cont.measurable
  change (∫⁻ z, (fun x : ℝ ↦ ‖x‖ₑ ^ 2) z ∂volume.withDensity (ENNReal.ofReal ∘ fZ)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hcomp_meas hen]
  have hcongr : (ENNReal.ofReal ∘ fZ * fun z : ℝ ↦ ‖z‖ₑ ^ 2) =
      fun z : ℝ ↦ ENNReal.ofReal (z ^ 2 * fZ z) := by
    ext z
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg z), sq_abs,
      ← ENNReal.ofReal_mul (hfZ_nn z), mul_comm (fZ z) (z ^ 2)]
  rw [hcongr]
  have hmeas : AEMeasurable (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2 * fZ z)) volume :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_pow 2).mul hfZ_cont).measurable).aemeasurable
  rw [lintegral_add_neg_Ioi hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  have heven : fZ (-z) = fZ z := expSymmConvDensity_neg hX hY hSymm z
  rw [neg_sq, heven, ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg z) (hfZ_nn z))
    (mul_nonneg (sq_nonneg z) (hfZ_nn z))]
  congr 1
  ring

/-- Second-moment identity `∫⁻ ω, ‖X ω + Y ω‖ₑ ^ 2 ∂P = ∫⁻ z in Ioi 0, ENNReal.ofReal (z ^ 2 * φ z)`
for an independent symmetrizer of a unit-rate exponential random variable. -/
theorem expSymm_secondMoment_add_eq (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) :
    ∫⁻ ω, ‖X ω + Y ω‖ₑ ^ 2 ∂P =
      ∫⁻ z in Set.Ioi 0,
        ENNReal.ofReal (z ^ 2 * (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)) :=
  lintegral_enorm_sq_add_eq hX hY hSymm

/-- Extended-nonnegative variance of a unit-rate exponential random variable is `1`. -/
theorem evariance_eq_one_of_hasLaw_expMeasure (hX : HasLaw X (expMeasure 1) P) :
    evariance X P = 1 := by
  have hX2 : MemLp X 2 P := hX.memLp (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
  rw [← hX2.ofReal_variance_eq, hX.variance_eq,
    TauCeti.Probability.variance_id_expMeasure zero_lt_one]
  norm_num

/-- Variance additivity `evariance (X + Y) P = evariance X P + evariance Y P` and half-line
second-moment representation when `Y ∈ L²(P)`. -/
theorem expSymm_evariance_add_eq (hX : HasLaw X (expMeasure 1) P) (hY : HasPDF Y P)
    (hSymm : IsIndepSymmetrizer X Y P) (hY2 : MemLp Y 2 P) :
    evariance (X + Y) P = evariance X P + evariance Y P ∧
      evariance (X + Y) P =
        ∫⁻ z in Set.Ioi 0,
          ENNReal.ofReal
            (z ^ 2 * (2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z)) := by
  have hX2 : MemLp X 2 P := hX.memLp (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
  have hXY2 : MemLp (X + Y) 2 P := hX2.add hY2
  have hadd : evariance (X + Y) P = evariance X P + evariance Y P := by
    rw [← hXY2.ofReal_variance_eq, ← hX2.ofReal_variance_eq, ← hY2.ofReal_variance_eq,
      hSymm.indepFun.variance_add hX2 hY2,
      ENNReal.ofReal_add (variance_nonneg X P) (variance_nonneg Y P)]
  have hmean : P[X + Y] = 0 :=
    (integral_map (hX.aemeasurable.add (HasPDF.aemeasurable Y P volume))
      aestronglyMeasurable_id).symm.trans
      (@MeasureTheory.integral_eq_zero_of_odd ℝ ℝ _ _ _ _ _ (P.map (X + Y))
        hSymm.isNegInvariant id fun _ ↦ rfl)
  have hev_eq : evariance (X + Y) P = ∫⁻ ω, ‖X ω + Y ω‖ₑ ^ 2 ∂P := by
    rw [evariance_def' hXY2.aestronglyMeasurable, hmean]
    simp
  exact ⟨hadd, hev_eq.trans (lintegral_enorm_sq_add_eq hX hY hSymm)⟩

/-- Exponential rigidity: if `2 * expSymmConvDensity fY z = Real.exp (-z)` for all `z ≥ 0`, then
`Y` has the same distribution as `-X`. -/
theorem identDistrib_neg_of_two_mul_expSymmConvDensity_eq (hX : HasLaw X (expMeasure 1) P)
    (hY : HasPDF Y P) (hSymm : IsIndepSymmetrizer X Y P)
    (hφ : ∀ z ≥ 0,
      2 * expSymmConvDensity (fun y ↦ (pdf Y P volume y).toReal) z = Real.exp (-z)) :
    IdentDistrib Y (-X) P P := by
  let fY : ℝ → ℝ := fun y ↦ (pdf Y P volume y).toReal
  let fZ : ℝ → ℝ := expSymmConvDensity fY
  have heven := expSymmConvDensity_neg hX hY hSymm
  have hfZ_pos : ∀ z ≥ 0, fZ z = 2⁻¹ * Real.exp (-z) := fun z hz ↦ by
    have h : 2 * fZ z = Real.exp (-z) := hφ z hz
    linarith
  have hfZ_neg : ∀ z < 0, fZ z = 2⁻¹ * Real.exp z := fun z hz ↦ by
    dsimp only [fZ]
    rw [← heven z]
    have h1 := hfZ_pos (-z) (neg_nonneg.mpr hz.le)
    dsimp only [fZ] at h1
    rw [neg_neg] at h1
    exact h1
  have hd_pos : ∀ z > 0, HasDerivAt fZ (-(2⁻¹ * Real.exp (-z))) z := fun z hz ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 2⁻¹ * Real.exp (-t)) (-(2⁻¹ * Real.exp (-z))) z := by
      simpa [mul_neg] using ((hasDerivAt_neg z).exp).const_mul (2⁻¹ : ℝ)
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ hfZ_pos t ht.out.le)
  have hd_neg : ∀ z < 0, HasDerivAt fZ (2⁻¹ * Real.exp z) z := fun z hz ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 2⁻¹ * Real.exp t) (2⁻¹ * Real.exp z) z :=
      (Real.hasDerivAt_exp z).const_mul (2⁻¹ : ℝ)
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ hfZ_neg t ht)
  have hne0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
  have hfY_ae : fY =ᵐ[volume] fun z ↦ if z < 0 then Real.exp z else 0 := by
    filter_upwards [ae_hasDerivAt_expSymmConvDensity hY, hne0] with z hz hz0
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have hu := hz.unique (hd_neg z hlt)
      change fY z - fZ z = 2⁻¹ * Real.exp z at hu
      rw [hfZ_neg z hlt] at hu
      simp only [hlt, ↓reduceIte]
      linarith
    · have hu := hz.unique (hd_pos z hgt)
      change fY z - fZ z = -(2⁻¹ * Real.exp (-z)) at hu
      rw [hfZ_pos z hgt.le] at hu
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      linarith
  have hY_inst : HasPDF Y P := hY
  have hX_pdf : HasPDF X P := TauCeti.Probability.hasPDF_of_hasLaw_expMeasure hX
  have hnegX_pdf : HasPDF (-X) P := hasPDF_neg_of_hasPDF
  have hae_pdf : (fun z ↦ ENNReal.ofReal (pdf Y P volume z).toReal) =ᵐ[volume] pdf Y P volume :=
    pdf.ofReal_toReal_ae_eq
  have hPY : P.map Y =
      volume.withDensity fun z ↦ ENNReal.ofReal (if z < 0 then Real.exp z else 0) := by
    rw [map_eq_withDensity_pdf Y P volume]
    refine withDensity_congr_ae ?_
    filter_upwards [hae_pdf, hfY_ae] with z hz1 hz2
    rw [← hz1, ← hz2]
  have hPnegX : P.map (-X) =
      volume.withDensity fun z ↦ ENNReal.ofReal (if z < 0 then Real.exp z else 0) := by
    rw [map_eq_withDensity_pdf (-X) P volume]
    refine withDensity_congr_ae ?_
    have hX_exp := TauCeti.Probability.pdf_eq_exponentialPDF_of_hasLaw_expMeasure hX
    have hX_exp_neg : (fun z ↦ pdf X P volume (-z)) =ᵐ[volume] fun z ↦ exponentialPDF 1 (-z) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hX_exp
    filter_upwards [pdf_neg_of_hasPDF (X := X) (P := P), hX_exp_neg, hne0] with z hz1 hz2 hz0
    rw [hz1, hz2, exponentialPDF_eq]
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have h0 : 0 ≤ -z := neg_nonneg.mpr hlt.le
      simp [hlt, h0]
    · have h0 : ¬ (0 ≤ -z) := by linarith
      simp [not_lt.mpr hgt.le, h0]
  exact ⟨HasPDF.aemeasurable Y P volume, measurable_neg.comp_aemeasurable hX.aemeasurable,
    hPY.trans hPnegX.symm⟩

end ExponentialSymmetrization

/-! ### Part B: Discrete geometric convolution and deconvolution -/

section GeometricSymmetrization

private def intFoldEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ) + 1
    | Sum.inr k => -(k : ℤ)
  invFun m := if 0 < m then Sum.inl (m - 1).toNat else Sum.inr (-m).toNat
  left_inv x := by
    rcases x with k | k
    · have hpos : (0 : ℤ) < (k : ℤ) + 1 := by omega
      simp [hpos]
    · have hnpos : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
      simp only [hnpos, ↓reduceIte, neg_neg, Int.toNat_natCast]
  right_inv m := by
    by_cases hm : 0 < m <;> simp only [hm, ↓reduceIte] <;> omega

private lemma ennreal_tsum_shift {f : ℕ → ℝ≥0∞} (hf0 : f 0 = 0) :
    ∑' k : ℕ, f k = ∑' m : ℕ, f (m + 1) := by
  rw [tsum_eq_zero_add' (M := ℝ≥0∞) CompleteLattice.summable, hf0, zero_add]

private lemma tsum_int_eq_nat_add_neg (h : ℤ → ℝ≥0∞) :
    ∑' m : ℤ, h m = ∑' k : ℕ, (h ((k : ℤ) + 1) + h (-(k : ℤ))) := by
  rw [← Equiv.tsum_eq intFoldEquiv h,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, tsum_add]
  rfl

private lemma hasSum_measureReal_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    HasSum (fun m : α ↦ μ.real {m}) 1 := by
  have henn : ∑' m : α, μ {m} = 1 := by
    simpa only [one_mul, lintegral_const, measure_univ] using
      (lintegral_countable' (μ := μ) fun _ ↦ (1 : ℝ≥0∞)).symm
  let b : α → ℝ≥0 := fun m ↦ ⟨μ.real {m}, measureReal_nonneg⟩
  have hb_coe : ∀ m : α, ((b m : ℝ≥0) : ℝ≥0∞) = μ {m} := fun m ↦
    (ENNReal.ofReal_coe_nnreal).symm.trans (ENNReal.ofReal_toReal (measure_ne_top μ {m}))
  have hsumm_b : Summable b := ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp [hb_coe, henn])
  have hsumm : Summable (fun m : α ↦ μ.real {m}) := NNReal.summable_coe.mpr hsumm_b
  have hsum_eq : ∑' m : α, μ.real {m} = 1 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ measureReal_nonneg) zero_le_one,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm, ENNReal.ofReal_one]
    simpa [hb_coe] using henn
  exact hsum_eq ▸ hsumm.hasSum

private lemma hasSum_int_iff_nat_add_neg {h : ℤ → ℝ} {s : ℝ} (hs : Summable h) :
    HasSum h s ↔ HasSum (fun k : ℕ ↦ h ((k : ℤ) + 1) + h (-(k : ℤ))) s := by
  have hs_sum : Summable (h ∘ intFoldEquiv) := (Equiv.summable_iff intFoldEquiv).mpr hs
  have hs1 : Summable (fun k : ℕ ↦ h ((k : ℤ) + 1)) := hs_sum.comp_injective Sum.inl_injective
  have hs2 : Summable (fun k : ℕ ↦ h (-(k : ℤ))) := hs_sum.comp_injective Sum.inr_injective
  rw [hs.hasSum_iff, (hs1.add hs2).hasSum_iff, ← Equiv.tsum_eq intFoldEquiv h,
    hs1.tsum_sum hs2, hs1.tsum_add hs2]
  rfl

private lemma geomConv_tsum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℤ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hXY : IndepFun X Y P) (k : ℤ) :
    (P.map (X + Y)).real {k} =
      ∑' n : ℕ, (p * (1 - p) ^ n) * (P.map Y).real {k - (n : ℤ)} := by
  let p_ui : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hp_ne : p_ui ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  have henn : (P.map (X + Y)) {k} =
      ∑' n : ℕ, ENNReal.ofReal ((p * (1 - p) ^ n) * (P.map Y).real {k - (n : ℤ)}) := by
    rw [hXY.map_add_eq_map_conv_map₀ hX.aemeasurable hYm, hX.map_eq, Measure.conv,
      Measure.map_apply measurable_add (measurableSet_singleton k),
      Measure.prod_apply (measurable_add (measurableSet_singleton k))]
    have hpre : ∀ x : ℤ,
        Prod.mk x ⁻¹' ((fun z : ℤ × ℤ ↦ z.1 + z.2) ⁻¹' {k}) = {k - x} := fun x ↦ by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    simp_rw [hpre]
    rw [lintegral_map (Measurable.of_discrete) (Measurable.of_discrete),
      lintegral_countable' (μ := geometricMeasure p_ui)]
    refine tsum_congr fun n ↦ ?_
    rw [mul_comm, geometricMeasure_singleton hp_ne n,
      ← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {k - Int.ofNat n}),
      ← ENNReal.ofReal_mul (geometricMeasure_nonneg p_ui n)]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    change ((1 - p) ^ n * p) * (P.map Y).real {k - (n : ℤ)} =
      p * (1 - p) ^ n * (P.map Y).real {k - (n : ℤ)}
    ring
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  have hdom : Summable (fun n : ℕ ↦ p * (1 - p) ^ n) :=
    (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left p
  have hsumm : Summable (fun n : ℕ ↦ (p * (1 - p) ^ n) * (P.map Y).real {k - (n : ℤ)}) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq0 n)) measureReal_nonneg)
      (fun n ↦ mul_le_of_le_one_right (mul_nonneg hp0.le (pow_nonneg hq0 n))
        measureReal_le_one) hdom
  have hof : ENNReal.ofReal ((P.map (X + Y)).real {k}) =
      ENNReal.ofReal (∑' n : ℕ, (p * (1 - p) ^ n) * (P.map Y).real {k - (n : ℤ)}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P.map (X + Y)) {k}), henn,
      ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq0 n)) measureReal_nonneg) hsumm]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (p * (1 - p) ^ n) * (P.map Y).real {k - (n : ℤ)} :=
    tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq0 n)) measureReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg htsum_nn).mp hof

private lemma geomSymm_fZ_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℤ}
    (hSymm : IsIndepSymmetrizer X Y P) (m : ℤ) :
    (P.map (X + Y)).real {-m} = (P.map (X + Y)).real {m} := by
  have hneg_pre : Neg.neg ⁻¹' ({-m} : Set ℤ) = {m} := by
    ext x
    simp
  rw [← hSymm.map_neg_add_eq, map_measureReal_apply measurable_neg (measurableSet_singleton (-m)),
    hneg_pre, hSymm.map_neg_add_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℤ} {p : ℝ}

/-- Discrete geometric deconvolution recurrence: `p * fY k = fZ k - (1 - p) * fZ (k - 1)` for all
`k : ℤ`, where `fY k = (P.map Y).real {k}` and `fZ k = (P.map (X + Y)).real {k}`. -/
theorem geomSymm_deconv_eq (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ∀ k : ℤ,
      p * (P.map Y).real {k} =
        (P.map (X + Y)).real {k} - (1 - p) * (P.map (X + Y)).real {k - 1} := by
  intro k
  let q : ℝ := 1 - p
  let fY : ℤ → ℝ := fun m ↦ (P.map Y).real {m}
  let fZ : ℤ → ℝ := fun m ↦ (P.map (X + Y)).real {m}
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1.le
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hdom : Summable (fun n : ℕ ↦ p * q ^ n) :=
    (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left p
  have hsumm : Summable (fun n : ℕ ↦ (p * q ^ n) * fY (k - (n : ℤ))) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq0 n)) measureReal_nonneg)
      (fun n ↦ mul_le_of_le_one_right (mul_nonneg hp0.le (pow_nonneg hq0 n)) measureReal_le_one)
      hdom
  have hk := geomConv_tsum_eq hp0 hp1 hX hYm hSymm.indepFun k
  have hk1 := geomConv_tsum_eq hp0 hp1 hX hYm hSymm.indepFun (k - 1)
  change fZ k = ∑' n : ℕ, (p * q ^ n) * fY (k - (n : ℤ)) at hk
  change fZ (k - 1) = ∑' n : ℕ, (p * q ^ n) * fY (k - 1 - (n : ℤ)) at hk1
  rw [hsumm.tsum_eq_zero_add] at hk
  have hshift : (∑' n : ℕ, (p * q ^ (n + 1)) * fY (k - ((n + 1 : ℕ) : ℤ))) =
      q * fZ (k - 1) := by
    rw [hk1, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hidx : k - ((n + 1 : ℕ) : ℤ) = k - 1 - (n : ℤ) := by omega
    rw [hidx, pow_succ']
    ring
  simp only [CharP.cast_eq_zero, pow_zero, mul_one, sub_zero] at hk
  rw [hshift] at hk
  change p * fY k = fZ k - q * fZ (k - 1)
  linarith

/-- Discrete folding identity: `fY (k + 1) + fY (-k) = fZ (k + 1) + fZ k` for all `k : ℕ`. -/
theorem geomSymm_fold_eq (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ∀ k : ℕ,
      (P.map Y).real {(k : ℤ) + 1} + (P.map Y).real {-(k : ℤ)} =
        (P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)} := by
  intro k
  have hdeconv := geomSymm_deconv_eq hp0 hp1 hX hYm hSymm
  have h1 := hdeconv ((k : ℤ) + 1)
  have h2 := hdeconv (-(k : ℤ))
  have hsub0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
  have hsub : -(k : ℤ) - 1 = -((k : ℤ) + 1) := by omega
  rw [hsub0] at h1
  rw [hsub, geomSymm_fZ_neg hSymm (k : ℤ), geomSymm_fZ_neg hSymm ((k : ℤ) + 1)] at h2
  have hsum :
      p * ((P.map Y).real {(k : ℤ) + 1} + (P.map Y).real {-(k : ℤ)}) =
        p * ((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}) := by
    linarith
  exact mul_left_cancel₀ hp0.ne' hsum

/-- Positivity, unit-sum normalization, and discrete geometric hazard-rate inequality for
`ψ k = fZ (k + 1) + fZ k`. -/
theorem geomSymm_psi_props (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    (∀ k : ℕ, 0 < (P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}) ∧
      HasSum
        (fun k : ℕ ↦ (P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)})
        1 ∧
      (∀ k : ℕ,
        (1 - p) *
          (∑' j : ℕ,
            ((P.map (X + Y)).real {((k + j : ℕ) : ℤ) + 1} +
              (P.map (X + Y)).real {((k + j : ℕ) : ℤ)})) ≤
          ∑' j : ℕ,
            ((P.map (X + Y)).real {((k + 1 + j : ℕ) : ℤ) + 1} +
              (P.map (X + Y)).real {((k + 1 + j : ℕ) : ℤ)})) := by
  let q : ℝ := 1 - p
  let fZ : ℤ → ℝ := fun k ↦ (P.map (X + Y)).real {k}
  let ψ : ℕ → ℝ := fun k ↦ fZ ((k : ℤ) + 1) + fZ (k : ℤ)
  have hfold := geomSymm_fold_eq hp0 hp1 hX hYm hSymm
  have hfY_sum : HasSum (fun m : ℤ ↦ (P.map Y).real {m}) 1 :=
    hasSum_measureReal_singleton (P.map Y)
  have hψ_sum : HasSum ψ 1 := by
    rw [hasSum_int_iff_nat_add_neg hfY_sum.summable] at hfY_sum
    exact hfY_sum.congr_fun fun k ↦ (hfold k).symm
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hfZ_zero_imp : ∀ m : ℤ, fZ m = 0 → ∀ j ≤ m, (P.map Y).real {j} = 0 := by
    intro m hm j hjm
    have hconv := geomConv_tsum_eq hp0 hp1 hX hYm hSymm.indepFun m
    change fZ m = ∑' n : ℕ, (p * q ^ n) * (P.map Y).real {m - (n : ℤ)} at hconv
    rw [hm] at hconv
    have hnn : ∀ n : ℕ, 0 ≤ (p * q ^ n) * (P.map Y).real {m - (n : ℤ)} :=
      fun n ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq_pos.le n)) measureReal_nonneg
    have hdom : Summable (fun n : ℕ ↦ p * q ^ n) :=
      (hasSum_geometric_of_lt_one hq_pos.le hq1).summable.mul_left p
    have hsumm : Summable (fun n : ℕ ↦ (p * q ^ n) * (P.map Y).real {m - (n : ℤ)}) :=
      Summable.of_nonneg_of_le hnn
        (fun n ↦ mul_le_of_le_one_right (mul_nonneg hp0.le (pow_nonneg hq_pos.le n))
          measureReal_le_one) hdom
    have hall : ∀ n : ℕ, (p * q ^ n) * (P.map Y).real {m - (n : ℤ)} = 0 := fun n ↦
      le_antisymm ((hsumm.le_tsum n fun r _ ↦ hnn r).trans_eq hconv.symm) (hnn n)
    have hn : m - ((m - j).toNat : ℤ) = j := by omega
    have hterm := hall (m - j).toNat
    rw [hn] at hterm
    exact (mul_eq_zero.mp hterm).resolve_left (mul_pos hp0 (pow_pos hq_pos _)).ne'
  have hψ_pos : ∀ k : ℕ, 0 < ψ k := by
    intro k
    by_contra hle
    push Not at hle
    have hk1 : fZ ((k : ℤ) + 1) = 0 := by
      have h1 : 0 ≤ fZ ((k : ℤ) + 1) := measureReal_nonneg
      have h2 : 0 ≤ fZ (k : ℤ) := measureReal_nonneg
      change fZ ((k : ℤ) + 1) + fZ (k : ℤ) ≤ 0 at hle
      linarith
    have hfY_le : ∀ j ≤ (k : ℤ) + 1, (P.map Y).real {j} = 0 := hfZ_zero_imp ((k : ℤ) + 1) hk1
    have hfZ_neg_zero : ∀ i : ℕ, fZ (-(i : ℤ)) = 0 := by
      intro i
      dsimp only [fZ]
      rw [geomConv_tsum_eq hp0 hp1 hX hYm hSymm.indepFun (-(i : ℤ))]
      have h0 : ∀ n : ℕ, (p * (1 - p) ^ n) * (P.map Y).real {-(i : ℤ) - (n : ℤ)} = 0 :=
        fun n ↦ by rw [hfY_le (-(i : ℤ) - (n : ℤ)) (by omega), mul_zero]
      simp [h0]
    have hfZ_nat_zero : ∀ i : ℕ, fZ (i : ℤ) = 0 := fun i ↦ by
      dsimp only [fZ]
      rw [← geomSymm_fZ_neg hSymm (i : ℤ)]
      exact hfZ_neg_zero i
    have hψ_zero : ∀ i : ℕ, ψ i = 0 := fun i ↦ by
      have h1 := hfZ_nat_zero (i + 1)
      push_cast at h1
      simp [ψ, h1, hfZ_nat_zero i]
    have h10 : (1 : ℝ) = 0 := by
      rw [← hψ_sum.tsum_eq]
      simp [hψ_zero]
    exact one_ne_zero h10
  have hψ_haz : ∀ k : ℕ, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j) := by
    intro k
    have hdeconv := geomSymm_deconv_eq hp0 hp1 hX hYm hSymm
    have hstep : ∀ m : ℕ, q * ψ m ≤ ψ (m + 1) := fun m ↦ by
      have h1 := hdeconv ((m : ℤ) + 1)
      have h2 := hdeconv ((m : ℤ) + 2)
      have hp1_nonneg : 0 ≤ p * (P.map Y).real {(m : ℤ) + 1} :=
        mul_nonneg hp0.le measureReal_nonneg
      have hp2_nonneg : 0 ≤ p * (P.map Y).real {(m : ℤ) + 2} :=
        mul_nonneg hp0.le measureReal_nonneg
      have hidx0 : (m : ℤ) + 1 - 1 = (m : ℤ) := by omega
      have hidx : (m : ℤ) + 2 - 1 = (m : ℤ) + 1 := by omega
      have hidx2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
      have hidx3 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      dsimp only [ψ, fZ]
      rw [hidx0] at h1
      rw [hidx] at h2
      rw [hidx2, hidx3]
      linarith
    have hs1 : Summable (fun j : ℕ ↦ ψ (k + j)) := by
      simpa only [add_comm k] using (summable_nat_add_iff k).mpr hψ_sum.summable
    have hs2 : Summable (fun j : ℕ ↦ ψ (k + 1 + j)) := by
      simpa only [add_comm (k + 1)] using (summable_nat_add_iff (k + 1)).mpr hψ_sum.summable
    rw [← tsum_mul_left]
    exact (hs1.mul_left q).tsum_le_tsum (fun j ↦ by
      have hj := hstep (k + j)
      rwa [show k + j + 1 = k + 1 + j by omega] at hj) hs2
  exact ⟨hψ_pos, hψ_sum, hψ_haz⟩

/-- Discrete Rényi power comparison between `ψ k = fZ (k + 1) + fZ k` on `ℕ` and `fY` on `ℤ`:
for `0 < a < 1`, `∑' k, ψ(k)^a ≤ ∑' m, fY(m)^a`; for `1 < a`, the reverse inequality holds. -/
theorem geomSymm_tsum_rpow_comparison (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) (a : ℝ) :
    (0 < a → a < 1 →
      ∑' k : ℕ,
        ENNReal.ofReal
          ((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}) ^ a ≤
      ∑' m : ℤ, ENNReal.ofReal ((P.map Y).real {m}) ^ a) ∧
    (1 < a →
      ∑' m : ℤ, ENNReal.ofReal ((P.map Y).real {m}) ^ a ≤
      ∑' k : ℕ,
        ENNReal.ofReal
          ((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}) ^ a) := by
  let fY : ℤ → ℝ := fun m ↦ (P.map Y).real {m}
  have hfold := geomSymm_fold_eq hp0 hp1 hX hYm hSymm
  rw [tsum_int_eq_nat_add_neg (fun m : ℤ ↦ ENNReal.ofReal (fY m) ^ a)]
  refine ⟨fun ha0 ha1 ↦ tsum_le_tsum fun k ↦ ?_, fun ha1 ↦ tsum_le_tsum fun k ↦ ?_⟩
  · rw [← hfold k]
    exact ofReal_add_rpow_le measureReal_nonneg measureReal_nonneg ha0 ha1
  · rw [← hfold k]
    exact rpow_add_le_ofReal_add measureReal_nonneg measureReal_nonneg ha1

/-- Discrete Shannon entropy comparison between `ψ k = fZ (k + 1) + fZ k` on `ℕ` and `fY` on
`ℤ`. -/
theorem geomSymm_shannon_comparison (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ∑' k : ℕ,
      ENNReal.ofReal
        (-(((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}) *
          Real.log ((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)}))) ≤
      ∑' m : ℤ, ENNReal.ofReal (-((P.map Y).real {m} * Real.log ((P.map Y).real {m}))) := by
  let fY : ℤ → ℝ := fun m ↦ (P.map Y).real {m}
  have hfold := geomSymm_fold_eq hp0 hp1 hX hYm hSymm
  rw [tsum_int_eq_nat_add_neg (fun m : ℤ ↦ ENNReal.ofReal (-(fY m * Real.log (fY m))))]
  refine tsum_le_tsum fun k ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← hfold k]
  exact neg_mul_log_add_le measureReal_nonneg measureReal_nonneg

/-- Discrete second-moment identity:
`∫⁻ ω, ‖(X ω + Y ω : ℝ)‖ₑ ^ 2 ∂P = ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k)`. -/
theorem geomSymm_secondMoment_add_eq (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P) :
    ∫⁻ ω, ‖(X ω + Y ω : ℝ)‖ₑ ^ 2 ∂P =
      ∑' k : ℕ,
        ENNReal.ofReal
          (((k + 1 : ℕ) : ℝ) * (k : ℝ) *
            ((P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)})) := by
  let fZ : ℤ → ℝ := fun m ↦ (P.map (X + Y)).real {m}
  let ψ : ℕ → ℝ := fun k ↦ fZ ((k : ℤ) + 1) + fZ (k : ℤ)
  have hXYm : AEMeasurable (X + Y) P := hX.aemeasurable.add hYm
  have hcast_meas : Measurable (fun m : ℤ ↦ ‖(m : ℝ)‖ₑ ^ 2) := Measurable.of_discrete
  have hmid :
      (∑' m : ℤ, ENNReal.ofReal ((m : ℝ) ^ 2 * fZ m)) =
        ∑' m : ℕ, ENNReal.ofReal (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * fZ ((m : ℤ) + 1)) := by
    rw [tsum_int_eq_nat_add_neg (fun m : ℤ ↦ ENNReal.ofReal ((m : ℝ) ^ 2 * fZ m)), tsum_add]
    have hshift :
        (∑' k : ℕ, ENNReal.ofReal (((-(k : ℤ) : ℤ) : ℝ) ^ 2 * fZ (-(k : ℤ)))) =
          ∑' m : ℕ, ENNReal.ofReal (((((m : ℤ) + 1 : ℤ) : ℝ)) ^ 2 * fZ ((m : ℤ) + 1)) := by
      rw [ennreal_tsum_shift (by simp)]
      refine tsum_congr fun m ↦ ?_
      have hcast : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 = ((((m : ℤ) + 1 : ℤ) : ℝ)) ^ 2 := by
        push_cast; ring
      have hneg : fZ (-((m + 1 : ℕ) : ℤ)) = fZ ((m : ℤ) + 1) := by
        dsimp only [fZ]
        rw [geomSymm_fZ_neg hSymm ((m + 1 : ℕ) : ℤ),
          show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]
      rw [hcast, hneg]
    rw [hshift, ← tsum_add]
    refine tsum_congr fun m ↦ ?_
    have hnn : 0 ≤ ((((m : ℤ) + 1 : ℤ) : ℝ)) ^ 2 * fZ ((m : ℤ) + 1) :=
      mul_nonneg (sq_nonneg _) measureReal_nonneg
    rw [← ENNReal.ofReal_add hnn hnn]
    congr 1; push_cast; ring
  have hrhs :
      (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k)) =
        ∑' m : ℕ, ENNReal.ofReal (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * fZ ((m : ℤ) + 1)) := by
    have hsplit :
        (fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k)) =
          fun k : ℕ ↦
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * fZ ((k : ℤ) + 1)) +
              ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * fZ (k : ℤ)) := by
      ext k
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg)
        (mul_nonneg (by positivity) measureReal_nonneg)]
      congr 1; dsimp only [ψ]; ring
    rw [hsplit, tsum_add]
    have hshift :
        (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * fZ (k : ℤ))) =
          ∑' m : ℕ,
            ENNReal.ofReal (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * fZ ((m : ℤ) + 1)) := by
      rw [ennreal_tsum_shift (by simp)]
      refine tsum_congr fun m ↦ ?_
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]
    rw [hshift, ← tsum_add]
    refine tsum_congr fun m ↦ ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg)
      (mul_nonneg (by positivity) measureReal_nonneg)]
    congr 1; push_cast; ring
  have hlhs : ∫⁻ ω, ‖(X ω + Y ω : ℝ)‖ₑ ^ 2 ∂P =
      ∑' m : ℤ, ENNReal.ofReal ((m : ℝ) ^ 2 * fZ m) := by
    have hcongr_ω : (fun ω : Ω ↦ ‖(X ω + Y ω : ℝ)‖ₑ ^ 2) =
        fun ω : Ω ↦ (fun m : ℤ ↦ ‖(m : ℝ)‖ₑ ^ 2) ((X + Y) ω) := by
      ext ω; simp
    rw [hcongr_ω, ← lintegral_map' hcast_meas.aemeasurable hXYm,
      lintegral_countable' (μ := P.map (X + Y))]
    refine tsum_congr fun m ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_toReal (measure_ne_top (P.map (X + Y)) {m}),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  exact hlhs.trans (hmid.trans hrhs.symm)

/-- Discrete geometric rigidity: if `ψ k = p * q ^ k` for all `k : ℕ`, then `Y` has the same
distribution as `-X`. -/
theorem identDistrib_neg_of_geomSymm_psi_eq (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((geometricMeasure ⟨p, hp0.le, hp1.le⟩).map Int.ofNat) P)
    (hYm : AEMeasurable Y P) (hSymm : IsIndepSymmetrizer X Y P)
    (hψ : ∀ k : ℕ,
      (P.map (X + Y)).real {(k : ℤ) + 1} + (P.map (X + Y)).real {(k : ℤ)} = p * (1 - p) ^ k) :
    IdentDistrib Y (-X) P P := by
  let q : ℝ := 1 - p
  let fY : ℤ → ℝ := fun m ↦ (P.map Y).real {m}
  let fZ : ℤ → ℝ := fun m ↦ (P.map (X + Y)).real {m}
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have h1q : (1 : ℝ) + q ≠ 0 := by linarith
  have hrec : ∀ k : ℕ,
      fZ (k : ℤ) = p * q ^ k / (1 + q) + (-1 : ℝ) ^ k * (fZ 0 - p / (1 + q)) := by
    intro k
    induction k with
    | zero => simp only [CharP.cast_eq_zero, pow_zero, mul_one, one_mul]; ring
    | succ k ih =>
      have hk : fZ ((k : ℤ) + 1) + fZ (k : ℤ) = p * q ^ k := hψ k
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
        show fZ ((k : ℤ) + 1) = p * q ^ k - fZ (k : ℤ) by linarith, ih, pow_succ', pow_succ']
      field_simp [h1q]; ring
  have hprops := geomSymm_psi_props hp0 hp1 hX hYm hSymm
  have hfZ_tend : Tendsto (fun k : ℕ ↦ fZ (k : ℤ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hprops.2.1.summable.tendsto_atTop_zero (fun _ ↦ measureReal_nonneg)
      (fun k ↦ le_add_of_nonneg_left measureReal_nonneg)
  have hq_tend : Tendsto (fun k : ℕ ↦ p * q ^ k / (1 + q)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul p).div_const (1 + q)
  have hdiff_tend : Tendsto (fun k : ℕ ↦ |fZ (k : ℤ) - p * q ^ k / (1 + q)|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hfZ_tend.sub hq_tend).abs
  have hc_eq : ∀ k : ℕ, |fZ (k : ℤ) - p * q ^ k / (1 + q)| = |fZ 0 - p / (1 + q)| := fun k ↦ by
    have h1 : fZ (k : ℤ) - p * q ^ k / (1 + q) = (-1 : ℝ) ^ k * (fZ 0 - p / (1 + q)) := by
      linarith [hrec k]
    rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hc0 : fZ 0 - p / (1 + q) = 0 :=
    abs_eq_zero.mp
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hc_eq k).symm) hdiff_tend)
  have hfZ_int : ∀ m : ℤ, fZ m = p * q ^ m.natAbs / (1 + q) := by
    intro m
    have hnat : ∀ k : ℕ, fZ (k : ℤ) = p * q ^ k / (1 + q) := fun k ↦ by
      rw [hrec k, hc0, mul_zero, add_zero]
    rcases le_total 0 m with hm | hm
    · conv_lhs => rw [← Int.natAbs_of_nonneg hm]
      exact hnat m.natAbs
    · dsimp only [fZ]
      rw [← geomSymm_fZ_neg hSymm m, ← Int.ofNat_natAbs_of_nonpos hm]
      exact hnat m.natAbs
  have hfY_int : ∀ m : ℤ, fY m = if m ≤ 0 then p * q ^ m.natAbs else 0 := by
    intro m
    have hdeconv := geomSymm_deconv_eq hp0 hp1 hX hYm hSymm m
    change p * fY m = fZ m - q * fZ (m - 1) at hdeconv
    rw [hfZ_int m, hfZ_int (m - 1)] at hdeconv
    by_cases hm : m ≤ 0
    · simp only [hm, ↓reduceIte]
      rw [show (m - 1).natAbs = m.natAbs + 1 by omega, pow_succ'] at hdeconv
      have hp_eq : 1 - q = p := by dsimp only [q]; ring
      have hmul : p * fY m = p * (p * q ^ m.natAbs) := by
        calc p * fY m
            = p * q ^ m.natAbs / (1 + q) - q * (p * (q * q ^ m.natAbs) / (1 + q)) := hdeconv
          _ = p * q ^ m.natAbs * ((1 - q) * (1 + q)) / (1 + q) := by ring
          _ = p * (p * q ^ m.natAbs) := by rw [hp_eq]; field_simp [h1q]
      exact mul_left_cancel₀ hp0.ne' hmul
    · simp only [hm, ↓reduceIte]
      rw [show m.natAbs = (m - 1).natAbs + 1 by omega, pow_succ'] at hdeconv
      have hmul : p * fY m = 0 := by
        calc p * fY m
            = p * (q * q ^ (m - 1).natAbs) / (1 + q) -
                q * (p * q ^ (m - 1).natAbs / (1 + q)) := hdeconv
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hp0.ne'
  let p_ui : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hp_ne : p_ui ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  have hmap_eq : P.map Y = P.map (-X) := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    have hreal : fY m = (P.map (-X)).real {m} := by
      have hneg_map : P.map (-X) = ((geometricMeasure p_ui).map Int.ofNat).map Neg.neg := by
        change P.map (Neg.neg ∘ X) = _
        rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX.aemeasurable,
          hX.map_eq]
      rw [hneg_map, map_measureReal_apply measurable_neg (measurableSet_singleton m),
        map_measureReal_apply Measurable.of_discrete (measurable_neg (measurableSet_singleton m)),
        show Neg.neg ⁻¹' ({m} : Set ℤ) = {-m} by ext x; simp, hfY_int m]
      by_cases hm : m ≤ 0
      · simp only [hm, ↓reduceIte]
        have hpre_nat : Int.ofNat ⁻¹' ({-m} : Set ℤ) = {m.natAbs} := by
          ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.ofNat_eq_natCast]; omega
        rw [hpre_nat, geometricMeasure_real_singleton hp_ne m.natAbs]
        change p * q ^ m.natAbs = (1 - p) ^ m.natAbs * p
        dsimp only [q]; ring
      · simp only [hm, ↓reduceIte]
        have hpre_nat : Int.ofNat ⁻¹' ({-m} : Set ℤ) = ∅ := by
          ext n
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            Int.ofNat_eq_natCast]
          omega
        rw [hpre_nat, measureReal_empty]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {m}),
      ← ENNReal.ofReal_toReal (measure_ne_top (P.map (-X)) {m})]
    exact congrArg ENNReal.ofReal hreal
  exact ⟨hYm, measurable_neg.comp_aemeasurable hX.aemeasurable, hmap_eq⟩

end GeometricSymmetrization

end PaperLib.ProbabilityTheory
