module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import PaperLib.InformationTheory.KullbackLeibler.ExponentialPinsker
public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Quadratic-Exponential Weighted Pinsker and Gaussian Concentration Criteria

This module establishes quadratic-exponential transportation–entropy bounds and Gaussian
concentration criteria linking exponential square-distance integrability to Marton's `T₁` and
Talagrand's `T₂` transportation–entropy inequalities:

* **Bolley–Villani Corollary 2.4 (`sq_fVariationDist_le_two_mul_klDiv`,
  `wassersteinDist_le_sqrt_klDiv`)**:
  under quadratic-exponential integrability `Integrable (fun x ↦ Real.exp (φ x ^ 2)) ν`
  (respectively `Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ (2 * p))) ν`),
  `MeasureTheory.fVariationDist φ μ ν ^ 2 ≤ 2 * (5 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂ν)) *
  (klDiv μ ν).toReal` and `(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal` scales as
  `(klDiv μ ν).toReal ^ (1 / (2 * p))`.
* **Djellout–Guillin–Wu / Bolley–Villani `T₁` criteria
  (`hasTransportEntropy_of_integrable_exp_sq_dist`,
  `hasTransportEntropy_of_double_integral_exp_sq_dist`,
  `hasSubgaussianMGF_of_integrable_exp_sq_dist`)**:
  pointwise or double-integral Gaussian integrability `∫ exp(ε d(x, x₀)²) dν < ∞` implies
  `InformationTheory.HasTransportEntropy ν c` with explicit constant
  `c = Real.toNNReal (2 * ε⁻¹ *
    (5 / 2 + (1 / 2) * Real.log (∫ x, Real.exp (ε * dist x x₀ ^ 2) ∂ν)))`,
  and hence sub-Gaussian concentration of all `K`-Lipschitz observables via Bobkov–Götze duality.
* **Gozlan dimension-free product Gaussian concentration
  (`hasSubgaussianMGF_pi_toLp_two_of_hasQuadraticTransportEntropy`,
  `hasSubgaussianMGF_pi_euclideanSpace_of_hasQuadraticTransportEntropy`)**:
  a probability measure satisfying Talagrand's quadratic transportation–entropy inequality `T₂(c)`
  enjoys dimension-free sub-Gaussian concentration for all `K`-Lipschitz functions on finite
  `ℓ²`-products and `EuclideanSpace ℝ ι`.

## Main declarations

* `InformationTheory.sq_fVariationDist_le_two_mul_klDiv`: quadratic-exponential weighted Pinsker
  inequality.
* `InformationTheory.wassersteinDist_le_sqrt_klDiv`: `p`-Wasserstein square-root KL bound under
  `2p`-exponential integrability.
* `InformationTheory.hasTransportEntropy_of_integrable_exp_sq_dist`,
  `InformationTheory.hasTransportEntropy_of_double_integral_exp_sq_dist`,
  `InformationTheory.hasSubgaussianMGF_of_integrable_exp_sq_dist`: explicit `T₁` and Lipschitz
  sub-Gaussian concentration from Gaussian integrability.
* `InformationTheory.hasSubgaussianMGF_pi_toLp_two_of_hasQuadraticTransportEntropy`,
  `InformationTheory.hasSubgaussianMGF_pi_euclideanSpace_of_hasQuadraticTransportEntropy`:
  dimension-free `ℓ²`-product sub-Gaussian concentration from `T₂(c)`.
* `InformationTheory.sq_fVariationDist_eq_zero_of_klDiv_eq_zero`,
  `InformationTheory.wassersteinDist_le_sqrt_klDiv_dirac`: zero-divergence and Dirac
  specializations.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

section BolleyVillaniCor24

variable {X : Type*} [MeasurableSpace X]

/-- **Bolley–Villani Corollary 2.4(a) (quadratic-exponential weighted Pinsker inequality)**:
if `μ` and `ν` are probability measures with finite Kullback–Leibler divergence
`klDiv μ ν ≠ ∞`, and `φ : X → ℝ` is a nonnegative measurable function such that
`x ↦ Real.exp (φ x ^ 2)` is `ν`-integrable, then
`MeasureTheory.fVariationDist φ μ ν ^ 2 ≤
  2 * (5 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂ν)) * (klDiv μ ν).toReal`. -/
theorem sq_fVariationDist_le_two_mul_klDiv {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) ν) (hkl : klDiv μ ν ≠ ∞) :
    MeasureTheory.fVariationDist φ μ ν ^ 2 ≤
      2 * (5 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂ν)) * (klDiv μ ν).toReal := by
  classical
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hf_nonneg : ∀ x, 0 ≤ (μ.rnDeriv ν x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  have hkl_nonneg : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  set I : ℝ := ∫ x, Real.exp (φ x ^ 2) ∂ν
  have hI_ge_one : 1 ≤ I := by
    have h1 : (∫ _ : X, (1 : ℝ) ∂ν) ≤ I :=
      integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (sq_nonneg _)
    simpa using h1
  have hlogI_nonneg : 0 ≤ Real.log I := Real.log_nonneg hI_ge_one
  set T : ℝ := MeasureTheory.tvDist μ ν
  have hT_nonneg : 0 ≤ T := ENNReal.toReal_nonneg
  have hT_sq_le : T ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
    have hp' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hkl) hp
    simpa [T, MeasureTheory.tvDist, ENNReal.toReal_pow] using hp'
  have hφ_le_sq : ∀ x, φ x ≤ φ x ^ 2 + 1 := fun x ↦ by nlinarith [sq_nonneg (φ x - 1)]
  have hexp_φ_int : Integrable (fun x ↦ Real.exp (φ x)) ν :=
    Integrable.mono' (hexp.mul_const (Real.exp 1))
      (Real.measurable_exp.comp hφ).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (φ x) ≤ Real.exp (φ x ^ 2 + 1) := Real.exp_le_exp.2 (hφ_le_sq x)
          _ = Real.exp (φ x ^ 2) * Real.exp 1 := Real.exp_add _ _)
  have hφ_abs_int : Integrable (fun x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|) ν := by
    refine Integrable.mono'
      (hklFun_int.add ((hexp_φ_int.sub (integrable_const 1)).add hexp_φ_int))
      (hφ.mul (hf_meas.sub measurable_const).norm).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hφ0 x)]
    have habs_le : |(μ.rnDeriv ν x).toReal - 1| ≤ (μ.rnDeriv ν x).toReal + 1 :=
      (abs_sub _ _).trans (by simp [abs_of_nonneg (hf_nonneg x)])
    have hmul1 : φ x * |(μ.rnDeriv ν x).toReal - 1| ≤
        (μ.rnDeriv ν x).toReal * φ x + φ x := by
      have := mul_le_mul_of_nonneg_left habs_le (hφ0 x)
      linarith [mul_comm (φ x) (μ.rnDeriv ν x).toReal]
    have hmul2 := TauCeti.mul_sub_exp_sub_one_le_klFun (hf_nonneg x) (φ x)
    have hφ_exp := Real.add_one_le_exp (φ x)
    simp only [Pi.add_apply, Pi.sub_apply]; linarith
  have hφ_fvar : MeasureTheory.fVariationDist φ μ ν =
      ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν :=
    fVariationDist_eq_rnDeriv_integral hφ hφ0 hμν hφ_abs_int
  rcases eq_or_lt_of_le hT_nonneg with hT0 | hT_pos
  · have h1 := fVariationDist_eq_rnDeriv_integral (φ := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ ↦ zero_le_one) hμν ((hf_int.sub (integrable_const 1)).abs.congr
        (.of_forall fun _ ↦ by simp))
    simp only [MeasureTheory.fVariationDist_const_one_eq_tvDist, one_mul] at h1
    have hint0 : ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν = 0 := by
      simpa [T, ← hT0] using h1.symm
    have hae0 : ∀ᵐ x ∂ν, |(μ.rnDeriv ν x).toReal - 1| = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        (hf_int.sub (integrable_const 1)).abs).1 hint0
    have hfvar0 : MeasureTheory.fVariationDist φ μ ν = 0 := by
      rw [hφ_fvar]
      exact integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
    rw [hfvar0, sq, zero_mul]
    positivity
  · obtain ⟨hη_prob, hkl_η_ne_top, hlem22⟩ := tvDist_sq_mul_klDiv_le_ten_mul_klDiv hkl hT_pos
    let g : X → ℝ := fun x ↦ |(μ.rnDeriv ν x).toReal - 1| / T
    have hg_meas : Measurable g := ((hf_meas.sub measurable_const).norm).div_const T
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (abs_nonneg _) hT_pos.le
    let η : Measure X := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
    have : IsProbabilityMeasure η := hη_prob
    have hην : η ≪ ν := withDensity_absolutelyContinuous _ _
    have hrn_η : η.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (g x) :=
      Measure.rnDeriv_withDensity ν hg_meas.ennreal_ofReal
    have hrn_η_real : (fun x ↦ (η.rnDeriv ν x).toReal) =ᵐ[ν] g :=
      hrn_η.mono fun x hx ↦ by dsimp only; rw [hx, ENNReal.toReal_ofReal (hg_nonneg x)]
    have hgφ_int : Integrable (fun x ↦ g x * φ x) ν := by
      refine (hφ_abs_int.div_const T).congr (.of_forall fun x ↦ ?_)
      dsimp [g]; ring
    have hgφ_sq_int : Integrable (fun x ↦ g x * φ x ^ 2) ν := by
      have hdom : Integrable
          (fun x ↦ (klFun (μ.rnDeriv ν x).toReal + (Real.exp (φ x ^ 2) - 1) +
            Real.exp (φ x ^ 2)) / T) ν := by
        convert ((hklFun_int.add ((hexp.sub (integrable_const 1)).add hexp)).div_const T) using 1
        ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      refine Integrable.mono' hdom
        (hg_meas.mul (hφ.pow_const 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nonneg x) (sq_nonneg _))]
      have habs_le : |(μ.rnDeriv ν x).toReal - 1| ≤ (μ.rnDeriv ν x).toReal + 1 :=
        (abs_sub _ _).trans (by simp [abs_of_nonneg (hf_nonneg x)])
      have hmul1 : |(μ.rnDeriv ν x).toReal - 1| * φ x ^ 2 ≤
          (μ.rnDeriv ν x).toReal * φ x ^ 2 + φ x ^ 2 := by
        have := mul_le_mul_of_nonneg_right habs_le (sq_nonneg (φ x))
        linarith
      have hmul2 := TauCeti.mul_sub_exp_sub_one_le_klFun (hf_nonneg x) (φ x ^ 2)
      have hsq_exp := Real.add_one_le_exp (φ x ^ 2)
      have hnum : |(μ.rnDeriv ν x).toReal - 1| * φ x ^ 2 ≤
          klFun (μ.rnDeriv ν x).toReal + (Real.exp (φ x ^ 2) - 1) + Real.exp (φ x ^ 2) := by
        linarith
      dsimp [g]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hT_pos.le
    have hφ_int_η : Integrable φ η := by
      refine (integrable_rnDeriv_smul_iff hην).1
        (hgφ_int.congr (hrn_η_real.symm.mono fun x hx ↦ ?_))
      simp only [smul_eq_mul]; rw [hx]
    have hφ_sq_int_η : Integrable (fun x ↦ φ x ^ 2) η := by
      refine (integrable_rnDeriv_smul_iff hην).1
        (hgφ_sq_int.congr (hrn_η_real.symm.mono fun x hx ↦ ?_))
      simp only [smul_eq_mul]; rw [hx]
    have hint_φ_η : ∫ x, φ x ∂η = MeasureTheory.fVariationDist φ μ ν / T := by
      rw [← integral_rnDeriv_smul hην]
      have hcongr : ∫ x, (η.rnDeriv ν x).toReal • φ x ∂ν = ∫ x, g x * φ x ∂ν := by
        refine integral_congr_ae (hrn_η_real.mono fun x hx ↦ ?_)
        change (η.rnDeriv ν x).toReal * φ x = g x * φ x
        exact mul_eq_mul_right_iff.2 (Or.inl hx)
      rw [hcongr, hφ_fvar, ← integral_div]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp [g]; ring
    have hjensen : (∫ x, φ x ∂η) ^ 2 ≤ ∫ x, φ x ^ 2 ∂η := by
      set m : ℝ := ∫ x, φ x ∂η
      have hnonneg : 0 ≤ ∫ x, (φ x - m) ^ 2 ∂η := integral_nonneg fun x ↦ sq_nonneg _
      have hcalc : ∫ x, (φ x - m) ^ 2 ∂η = (∫ x, φ x ^ 2 ∂η) - m ^ 2 := by
        have h1 : ∫ x, (φ x - m) ^ 2 ∂η =
            ∫ x, (φ x ^ 2 - 2 * m * φ x + m ^ 2) ∂η :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
        have hint_sub : Integrable (fun x ↦ φ x ^ 2 - 2 * m * φ x) η := by
          convert hφ_sq_int_η.sub (hφ_int_η.const_mul (2 * m)) using 1
        rw [h1, integral_add hint_sub (integrable_const (m ^ 2)),
          integral_sub hφ_sq_int_η (hφ_int_η.const_mul (2 * m)),
          integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        dsimp [m]; ring
      linarith
    have hdv : ∫ x, φ x ^ 2 ∂η ≤ (klDiv η ν).toReal + Real.log I := by
      have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hφ_sq_int_η hexp
      have h2 := ENNReal.toReal_mono hkl_η_ne_top h1
      have hsub : ∫ x, φ x ^ 2 ∂η - Real.log I ≤ (klDiv η ν).toReal := by
        by_cases hpos_sub : 0 ≤ ∫ x, φ x ^ 2 ∂η - Real.log I
        · rwa [ENNReal.toReal_ofReal hpos_sub] at h2
        · push Not at hpos_sub
          have : 0 ≤ (klDiv η ν).toReal := ENNReal.toReal_nonneg
          linarith
      linarith
    have hsq_eq : MeasureTheory.fVariationDist φ μ ν ^ 2 = T ^ 2 * (∫ x, φ x ∂η) ^ 2 := by
      rw [hint_φ_η]; field_simp [hT_pos.ne']
    calc MeasureTheory.fVariationDist φ μ ν ^ 2
        = T ^ 2 * (∫ x, φ x ∂η) ^ 2 := hsq_eq
      _ ≤ T ^ 2 * (∫ x, φ x ^ 2 ∂η) :=
            mul_le_mul_of_nonneg_left hjensen (sq_nonneg T)
      _ ≤ T ^ 2 * ((klDiv η ν).toReal + Real.log I) :=
            mul_le_mul_of_nonneg_left hdv (sq_nonneg T)
      _ = T ^ 2 * (klDiv η ν).toReal + T ^ 2 * Real.log I := by ring
      _ ≤ 10 * (klDiv μ ν).toReal + (2 * (klDiv μ ν).toReal) * Real.log I :=
            add_le_add hlem22 (mul_le_mul_of_nonneg_right hT_sq_le hlogI_nonneg)
      _ = 2 * (5 + Real.log I) * (klDiv μ ν).toReal := by ring

/-- **Bolley–Villani Corollary 2.4(b) (`p`-Wasserstein bound under `2p`-exponential
integrability)**: on a second-countable pseudometric space `Y` with its Borel `σ`-algebra, if
`1 ≤ p`, `0 < ε`, `klDiv μ ν ≠ ∞`, and `x ↦ Real.exp (ε * dist x x₀ ^ (2 * p))` is
`ν`-integrable, then `(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
  2 * (ε⁻¹ * (5 / 2 + (1 / 2) *
    Real.log (∫ x, Real.exp (ε * dist x x₀ ^ (2 * p)) ∂ν))) ^ (1 / (2 * p)) *
      (klDiv μ ν).toReal ^ (1 / (2 * p))`. -/
theorem wassersteinDist_le_sqrt_klDiv {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (x₀ : Y) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ (2 * p))) ν) (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      2 * (ε⁻¹ * (5 / 2 + (1 / 2) *
        Real.log (∫ x, Real.exp (ε * dist x x₀ ^ (2 * p)) ∂ν))) ^ (1 / (2 * p)) *
        (klDiv μ ν).toReal ^ (1 / (2 * p)) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h2p_pos : 0 < 2 * p := by positivity
  let φ : Y → ℝ := fun x ↦ Real.sqrt ε * dist x x₀ ^ p
  have hφ_meas : Measurable φ :=
    measurable_const.mul ((measurable_id.dist measurable_const).pow_const p)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have hφ_sq : ∀ x, φ x ^ 2 = ε * dist x x₀ ^ (2 * p) := fun x ↦ by
    dsimp [φ]
    rw [mul_pow, Real.sq_sqrt hε.le, ← Real.rpow_natCast (dist x x₀ ^ p) 2,
      ← Real.rpow_mul dist_nonneg]
    push_cast; ring_nf
  have hexp_φ2 : Integrable (fun x ↦ Real.exp (φ x ^ 2)) ν :=
    hexp.congr (.of_forall fun x ↦ by dsimp only; rw [hφ_sq x])
  have hcor24a := sq_fVariationDist_le_two_mul_klDiv hφ_meas hφ0 hexp_φ2 hkl
  have hint_eq : (∫ x, Real.exp (φ x ^ 2) ∂ν) = ∫ x, Real.exp (ε * dist x x₀ ^ (2 * p)) ∂ν :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hφ_sq x])
  rw [hint_eq] at hcor24a
  have hdom : ∀ x, dist x x₀ ^ p ≤ (Real.sqrt ε)⁻¹ * φ x := fun x ↦ by
    dsimp [φ]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hε).ne', one_mul]
  have hφ_int_ν : Integrable φ ν :=
    Integrable.mono' (hexp_φ2.mul_const (Real.exp 1)) hφ_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]
        have hsq : φ x ≤ φ x ^ 2 + 1 := by nlinarith [sq_nonneg (φ x - 1)]
        calc φ x ≤ φ x ^ 2 + 1 := hsq
          _ ≤ Real.exp (φ x ^ 2 + 1) := by linarith [Real.add_one_le_exp (φ x ^ 2 + 1)]
          _ = Real.exp (φ x ^ 2) * Real.exp 1 := Real.exp_add _ _)
  have hφ_int_μ : Integrable φ μ := by
    obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
    have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
      (integrable_klFun_rnDeriv_iff hμν).2 hllr
    have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    have hexp_φ_int : Integrable (fun x ↦ Real.exp (φ x)) ν :=
      Integrable.mono' (hexp_φ2.mul_const (Real.exp 1))
        (Real.measurable_exp.comp hφ_meas).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          have hsq : φ x ≤ φ x ^ 2 + 1 := by nlinarith [sq_nonneg (φ x - 1)]
          calc Real.exp (φ x) ≤ Real.exp (φ x ^ 2 + 1) := Real.exp_le_exp.2 hsq
            _ = Real.exp (φ x ^ 2) * Real.exp 1 := Real.exp_add _ _)
    have hprod : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal • φ x) ν := by
      refine Integrable.mono' (hklFun_int.add (hexp_φ_int.sub (integrable_const 1)))
        (hf_meas.mul hφ_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hφ0 x)), Pi.add_apply, Pi.sub_apply]
      have hmul := TauCeti.mul_sub_exp_sub_one_le_klFun
        (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) (φ x)
      linarith
    exact (integrable_rnDeriv_smul_iff hμν).1 hprod
  have hφ_int_tv : Integrable φ (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
    rw [SignedMeasure.totalVariation]
    exact (hφ_int_μ.mono_measure
      (MeasureTheory.posPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)).add_measure
      (hφ_int_ν.mono_measure
        (MeasureTheory.negPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν))
  have hgw := MeasureTheory.generalWassersteinDist_rpow_max_one_le_fVariationDist
    (μ := μ) (ν := ν) (p := p) (c := (Real.sqrt ε)⁻¹) hp_pos (by simp) x₀ hφ_meas hφ0 hdom
    hφ_int_tv
  rw [MeasureTheory.generalWassersteinDist_def,
    MeasureTheory.generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp,
    max_eq_left hp] at hgw
  set W : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal
  have hW_nonneg : 0 ≤ W := ENNReal.toReal_nonneg
  set I : ℝ := ∫ x, Real.exp (ε * dist x x₀ ^ (2 * p)) ∂ν
  have hI_ge_one : 1 ≤ I := by
    have h1 : (∫ _ : Y, (1 : ℝ) ∂ν) ≤ I :=
      integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (by positivity)
    simpa using h1
  have hlogI_nonneg : 0 ≤ Real.log I := Real.log_nonneg hI_ge_one
  have hkl_nonneg : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  have hW_pow_2p : W ^ (2 * p) ≤
      (2 * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) ^ (1 / (2 * p)) *
        (klDiv μ ν).toReal ^ (1 / (2 * p))) ^ (2 * p) := by
    have hpow2 : (W ^ p) ^ 2 ≤
        (2 ^ (p - 1) * (Real.sqrt ε)⁻¹ * MeasureTheory.fVariationDist φ μ ν) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hW_nonneg _) hgw 2
    have hW_eq : W ^ (2 * p) = (W ^ p) ^ 2 := by
      rw [← Real.rpow_natCast (W ^ p) 2, ← Real.rpow_mul hW_nonneg]
      push_cast; ring_nf
    have h2p_eq : (2 : ℝ) ^ (2 * p) = (2 ^ (p - 1)) ^ 2 * 4 := by
      have h1 : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
      have h2 : (2 : ℝ) ^ (2 * p) = (2 ^ p) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ p) 2, ← Real.rpow_mul zero_le_two]
        push_cast; ring_nf
      rw [h2, ← h1]; ring
    have hrhs_pow :
        (2 * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) ^ (1 / (2 * p)) *
          (klDiv μ ν).toReal ^ (1 / (2 * p))) ^ (2 * p) =
        2 ^ (2 * p) * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) * (klDiv μ ν).toReal := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hkl_nonneg _),
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hkl_nonneg]
      have hinv : (1 / (2 * p)) * (2 * p) = 1 := one_div_mul_cancel h2p_pos.ne'
      rw [hinv, Real.rpow_one, Real.rpow_one]
    rw [hW_eq, hrhs_pow]
    calc (W ^ p) ^ 2
        ≤ (2 ^ (p - 1) * (Real.sqrt ε)⁻¹ * MeasureTheory.fVariationDist φ μ ν) ^ 2 := hpow2
      _ = (2 ^ (p - 1)) ^ 2 * ε⁻¹ * MeasureTheory.fVariationDist φ μ ν ^ 2 := by
            rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε.le]
      _ ≤ (2 ^ (p - 1)) ^ 2 * ε⁻¹ * (2 * (5 + Real.log I) * (klDiv μ ν).toReal) := by
            gcongr
      _ = ((2 ^ (p - 1)) ^ 2 * 4) * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) *
            (klDiv μ ν).toReal := by ring
      _ = 2 ^ (2 * p) * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) * (klDiv μ ν).toReal := by
            rw [← h2p_eq]
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hW_nonneg _) hW_pow_2p
    (by positivity : 0 ≤ 1 / (2 * p))
  rw [← Real.rpow_mul hW_nonneg, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel h2p_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  exact h1

end BolleyVillaniCor24

/-! ### Djellout–Guillin–Wu `T₁` and Gozlan product concentration criteria -/

section GaussianTransportAndConcentration

variable {X : Type*} [MeasurableSpace X]

/-- **Djellout–Guillin–Wu / Bolley–Villani `T₁` criterion (single-point Gaussian integrability)**:
if `ν` is a probability measure on a second-countable pseudometric space `Y` with
`∫ y, Real.exp (ε * dist y x₀ ^ 2) ∂ν < ∞` for some `x₀ : Y` and `0 < ε`, then `ν` satisfies
Marton's `L¹` transportation–entropy inequality `InformationTheory.HasTransportEntropy ν c` with
explicit constant
`c = Real.toNNReal (2 * ε⁻¹ * (5 / 2 + (1 / 2) * Real.log (∫ y, Real.exp (ε * dist y x₀ ^ 2) ∂ν)))`.
-/
theorem hasTransportEntropy_of_integrable_exp_sq_dist {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (x₀ : Y) {ε : ℝ}
    (hε : 0 < ε) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ 2)) ν) :
    HasTransportEntropy ν
      (Real.toNNReal (2 * ε⁻¹ * (5 / 2 + (1 / 2) *
        Real.log (∫ x, Real.exp (ε * dist x x₀ ^ 2) ∂ν)))) := by
  rw [hasTransportEntropy_def]
  intro μ hμ hkl
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hexp' : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ (2 * (1 : ℝ)))) ν := by
    simpa [mul_one] using hexp
  have hcor := wassersteinDist_le_sqrt_klDiv x₀ le_rfl hε hexp' hkl
  simp only [mul_one, Real.rpow_two] at hcor
  set I : ℝ := ∫ x, Real.exp (ε * dist x x₀ ^ 2) ∂ν
  have hI_ge_one : 1 ≤ I := by
    have h1 : (∫ _ : Y, (1 : ℝ) ∂ν) ≤ I :=
      integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (by positivity)
    simpa using h1
  have hlogI_nonneg : 0 ≤ Real.log I := Real.log_nonneg hI_ge_one
  set C : ℝ := 2 * ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hkl_nonneg : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  have hexp1_int : Integrable (fun x ↦ Real.exp (ε * dist x x₀)) ν :=
    Integrable.mono' (hexp.mul_const (Real.exp ε))
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.dist measurable_const))).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        have hsq : dist x x₀ ≤ dist x x₀ ^ 2 + 1 := by nlinarith [sq_nonneg (dist x x₀ - 1)]
        calc Real.exp (ε * dist x x₀) ≤ Real.exp (ε * dist x x₀ ^ 2 + ε) :=
              Real.exp_le_exp.2 (by nlinarith)
          _ = Real.exp (ε * dist x x₀ ^ 2) * Real.exp ε := Real.exp_add _ _)
  have hdist_int_ν : Integrable (fun x ↦ dist x x₀) ν :=
    Integrable.mono' (hexp1_int.div_const ε)
      (measurable_id.dist measurable_const).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, le_div_iff₀ hε]
        linarith [Real.add_one_le_exp (ε * dist x x₀)])
  have hdist_int_μ : Integrable (fun x ↦ dist x x₀) μ := by
    have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
      (integrable_klFun_rnDeriv_iff hμν).2 hllr
    have hf_meas : Measurable fun x ↦ (μ.rnDeriv ν x).toReal :=
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    have hprod : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal • (ε * dist x x₀)) ν := by
      refine Integrable.mono' (hklFun_int.add (hexp1_int.sub (integrable_const 1)))
        (hf_meas.mul
          (measurable_const.mul (measurable_id.dist measurable_const))).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hε.le dist_nonneg)),
        Pi.add_apply, Pi.sub_apply]
      have hmul := TauCeti.mul_sub_exp_sub_one_le_klFun
        (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) (ε * dist x x₀)
      linarith
    have h1 := (integrable_rnDeriv_smul_iff hμν).1 hprod
    exact (h1.const_mul ε⁻¹).congr (.of_forall fun x ↦ by
      simp only [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul])
  have hd_meas : Measurable fun z : Y × Y ↦ edist z.1 z.2 := measurable_edist
  have hmom_ν : TauCeti.HasFiniteMoment 1 ν := by
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top x₀ ν).2 ?_
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have hlint : ∫⁻ y, edist x₀ y ∂ν = ENNReal.ofReal (∫ x, dist x x₀ ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdist_int_ν (.of_forall fun _ ↦ dist_nonneg)]
      exact lintegral_congr fun y ↦ by simp [edist_dist, dist_comm]
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  have hmom_μ : TauCeti.HasFiniteMoment 1 μ := by
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top x₀ μ).2 ?_
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have hlint : ∫⁻ y, edist x₀ y ∂μ = ENNReal.ofReal (∫ x, dist x x₀ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdist_int_μ (.of_forall fun _ ↦ dist_nonneg)]
      exact lintegral_congr fun y ↦ by simp [edist_dist, dist_comm]
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd_meas hmom_μ).1 hmom_ν
  have hW_sq : (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2 ≤ 2 * C * (klDiv μ ν).toReal := by
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg (by simpa [ENNReal.ofReal_one] using hcor) 2
    have hr1 : ((ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) ^ (1 / (2 : ℝ))) ^ 2 =
        ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hr2 : ((klDiv μ ν).toReal ^ (1 / (2 : ℝ))) ^ 2 = (klDiv μ ν).toReal := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hkl_nonneg]
      norm_num
    calc (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2
        ≤ (2 * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) ^ (1 / (2 : ℝ)) *
            (klDiv μ ν).toReal ^ (1 / (2 : ℝ))) ^ 2 := by convert hsq using 2; norm_num
      _ = 4 * ((ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) ^ (1 / (2 : ℝ))) ^ 2 *
            ((klDiv μ ν).toReal ^ (1 / (2 : ℝ))) ^ 2 := by ring
      _ = 4 * (ε⁻¹ * (5 / 2 + (1 / 2) * Real.log I)) * (klDiv μ ν).toReal := by rw [hr1, hr2]
      _ = 2 * C * (klDiv μ ν).toReal := by dsimp [C]; ring
  rw [← ENNReal.ofReal_toReal hW_ne_top, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal hkl]
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC_nonneg, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_sq

/-- **Djellout–Guillin–Wu / Bolley–Villani `T₁` criterion (double-integral Gaussian
integrability)**: if `ν` is a probability measure on a second-countable pseudometric space `Y`
with `Integrable (fun p : Y × Y ↦ Real.exp (ε * dist p.1 p.2 ^ 2)) (ν.prod ν)` for `0 < ε`, then
there exists `x₀ : Y` satisfying the single-point Gaussian integrability condition, and hence `ν`
satisfies `InformationTheory.HasTransportEntropy ν c` for the corresponding explicit constant `c`.
-/
theorem hasTransportEntropy_of_double_integral_exp_sq_dist {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ε : ℝ}
    (hε : 0 < ε) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hexp : Integrable (fun p : Y × Y ↦ Real.exp (ε * dist p.1 p.2 ^ 2)) (ν.prod ν)) :
    ∃ x₀ : Y, Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ 2)) ν ∧
      HasTransportEntropy ν
        (Real.toNNReal (2 * ε⁻¹ * (5 / 2 + (1 / 2) *
          Real.log (∫ x, Real.exp (ε * dist x x₀ ^ 2) ∂ν)))) := by
  have hae : ∀ᵐ x₀ ∂ν, Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ 2)) ν :=
    (integrable_prod_iff' hexp.aestronglyMeasurable).1 hexp |>.1
  obtain ⟨x₀, hx₀⟩ := hae.exists
  have hx₀' : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ 2)) ν :=
    hx₀.congr (.of_forall fun _ ↦ rfl)
  exact ⟨x₀, hx₀', hasTransportEntropy_of_integrable_exp_sq_dist x₀ hε hx₀'⟩

/-- **Sub-Gaussian concentration of Lipschitz observables under Gaussian integrability**:
combining `hasTransportEntropy_of_integrable_exp_sq_dist` with Bobkov–Götze duality, every
`K`-Lipschitz observable `f : Y → ℝ` satisfies `HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν)
(K ^ 2 * c) ν` whenever `ν` has finite first moment and `∫ exp(ε d(x, x₀)²) dν < ∞`. -/
theorem hasSubgaussianMGF_of_integrable_exp_sq_dist {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (x₀ : Y) {ε : ℝ}
    (hε : 0 < ε) {ν : Measure Y} [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν)
    (hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ 2)) ν) {K : ℝ≥0} {f : Y → ℝ}
    (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν)
      (K ^ 2 * Real.toNNReal (2 * ε⁻¹ * (5 / 2 + (1 / 2) *
        Real.log (∫ x, Real.exp (ε * dist x x₀ ^ 2) ∂ν)))) ν :=
  (hasTransportEntropy_of_integrable_exp_sq_dist x₀ hε hexp).hasSubgaussianMGF_of_lipschitzWith
    hν hf

private lemma hasFiniteMoment_one_pi_toLp_two {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (ν i)) :
    TauCeti.HasFiniteMoment 1 ((Measure.pi ν).map (WithLp.toLp 2)) := by
  classical
  have h_ex : ∀ i, ∃ x : X i, ∫⁻ y, edist x y ^ (2 : ℝ) ∂(ν i) ≠ ∞ := fun i ↦ by
    obtain ⟨x⟩ : Nonempty (X i) := Measure.nonempty_of_neZero (μ := ν i)
    exact ⟨x, (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
      x (ν i)).1 (hmom i)⟩
  choose x hx using h_ex
  let x₀ : PiLp 2 X := WithLp.toLp 2 x
  have : IsProbabilityMeasure ((Measure.pi ν).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 (∀ i, X i)).aemeasurable).mpr
      inferInstance
  have hmom2 : TauCeti.HasFiniteMoment 2 ((Measure.pi ν).map (WithLp.toLp 2)) := by
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
      x₀ ((Measure.pi ν).map (WithLp.toLp 2))).2 ?_
    rw [lintegral_map (f := fun y : PiLp 2 X ↦ edist x₀ y ^ ENNReal.toReal 2)
      ((measurable_const.edist measurable_id).pow_const _)
      (WithLp.measurable_toLp 2 (∀ i, X i))]
    have hsum : ∀ y : ∀ i, X i,
        edist x₀ (WithLp.toLp 2 y) ^ (2 : ℝ) = ∑ i : ι, edist (x i) (y i) ^ (2 : ℝ) := fun y ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have heq := PiLp.edist_eq_sum hp x₀ (WithLp.toLp 2 y)
      simp only [ENNReal.toReal_ofNat, one_div] at heq
      rw [heq, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    simp_rw [ENNReal.toReal_ofNat, hsum]
    have hfin : ∀ s : Finset ι,
        ∫⁻ y : ∀ i, X i, ∑ i ∈ s, edist (x i) (y i) ^ (2 : ℝ) ∂Measure.pi ν ≠ ∞ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left ((measurable_const.edist (measurable_pi_apply a)).pow_const 2)]
        refine ENNReal.add_ne_top.2 ⟨?_, ih⟩
        have hmp := (MeasureTheory.measurePreserving_eval ν a).lintegral_comp
          (f := fun z : X a ↦ edist (x a) z ^ (2 : ℝ))
          ((measurable_const.edist measurable_id).pow_const _)
        change ∫⁻ y : ∀ i, X i, (fun z : X a ↦ edist (x a) z ^ (2 : ℝ)) (Function.eval a y)
          ∂Measure.pi ν ≠ ∞
        rw [hmp]
        exact hx a
    exact hfin Finset.univ
  have hd_meas : AEStronglyMeasurable (fun y : PiLp 2 X ↦ edist x₀ y)
      ((Measure.pi ν).map (WithLp.toLp 2)) :=
    (measurable_const.edist measurable_id).aestronglyMeasurable
  exact (TauCeti.hasFiniteMoment_iff_memLp_edist hd_meas).2
    ((hmom2.memLp hd_meas).mono_exponent one_le_two)

/-- **Gozlan dimension-free `ℓ²`-product Gaussian concentration**: if each factor measure `ν i` on
a standard Borel second-countable pseudometric space `X i` has finite second moment and satisfies
Talagrand's quadratic transportation–entropy inequality `HasQuadraticTransportEntropy (ν i) c`
with a common constant `c : ℝ≥0`, then every `K`-Lipschitz function `f` on `PiLp 2 X` satisfies
`HasSubgaussianMGF` with dimension-free parameter `K ^ 2 * c`. -/
theorem hasSubgaussianMGF_pi_toLp_two_of_hasQuadraticTransportEntropy {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, StandardBorelSpace (X i)] {ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0}
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (ν i))
    (hT : ∀ i, HasQuadraticTransportEntropy (ν i) c) {K : ℝ≥0} {f : PiLp 2 X → ℝ}
    (hf : LipschitzWith K f) :
    let μProd : Measure (PiLp 2 X) := (Measure.pi ν).map (WithLp.toLp 2)
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μProd) (K ^ 2 * c) μProd := by
  intro μProd
  have : IsProbabilityMeasure μProd :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 (∀ i, X i)).aemeasurable).mpr
      inferInstance
  have hT2 := hasQuadraticTransportEntropy_pi_toLp_two hmom hT
  have hT1 : HasTransportEntropy μProd c := hT2.hasTransportEntropy
  have hmom1 := hasFiniteMoment_one_pi_toLp_two hmom
  exact hT1.hasSubgaussianMGF_of_lipschitzWith hmom1 hf

/-- **Gozlan dimension-free Euclidean product Gaussian concentration**: specialization of
`hasSubgaussianMGF_pi_toLp_two_of_hasQuadraticTransportEntropy` to `EuclideanSpace ℝ ι`. -/
theorem hasSubgaussianMGF_pi_euclideanSpace_of_hasQuadraticTransportEntropy {ι : Type*}
    [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0}
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (ν i))
    (hT : ∀ i, HasQuadraticTransportEntropy (ν i) c) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    let μProd : Measure (EuclideanSpace ℝ ι) :=
      (Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μProd) (K ^ 2 * c) μProd :=
  hasSubgaussianMGF_pi_toLp_two_of_hasQuadraticTransportEntropy hmom hT hf

/-- Zero Kullback–Leibler divergence forces the squared quadratic-exponential weighted variation
`MeasureTheory.fVariationDist φ μ ν ^ 2` to vanish. -/
theorem sq_fVariationDist_eq_zero_of_klDiv_eq_zero {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) ν) (hkl : klDiv μ ν = 0) :
    MeasureTheory.fVariationDist φ μ ν ^ 2 = 0 := by
  have hne : klDiv μ ν ≠ ∞ := by rw [hkl]; exact ENNReal.zero_ne_top
  have hle := sq_fVariationDist_le_two_mul_klDiv hφ hφ0 hexp hne
  rw [hkl, ENNReal.toReal_zero, mul_zero] at hle
  exact le_antisymm hle (sq_nonneg _)

/-- Specialization of `wassersteinDist_le_sqrt_klDiv` to a Dirac reference measure
`Measure.dirac x₀`, where the `2p`-exponential integral evaluates to `1`. -/
theorem wassersteinDist_le_sqrt_klDiv_dirac {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] (x₀ : Y) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) {μ : Measure Y}
    [IsProbabilityMeasure μ] (hkl : klDiv μ (Measure.dirac x₀) ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac x₀)).toReal ≤
      2 * ((5 / 2 : ℝ) * ε⁻¹) ^ (1 / (2 * p)) *
        (klDiv μ (Measure.dirac x₀)).toReal ^ (1 / (2 * p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hexp : Integrable (fun x ↦ Real.exp (ε * dist x x₀ ^ (2 * p))) (Measure.dirac x₀) :=
    integrable_dirac (by simp [Real.zero_rpow (by positivity : (2 * p : ℝ) ≠ 0)])
  have h := wassersteinDist_le_sqrt_klDiv x₀ hp hε hexp hkl
  have hint : ∫ x, Real.exp (ε * dist x x₀ ^ (2 * p)) ∂(Measure.dirac x₀) = 1 := by
    rw [integral_dirac]; simp [Real.zero_rpow (by positivity : (2 * p : ℝ) ≠ 0)]
  rw [hint, Real.log_one, mul_zero, add_zero, mul_comm ε⁻¹ (5 / 2 : ℝ)] at h
  exact h

end GaussianTransportAndConcentration

end InformationTheory
