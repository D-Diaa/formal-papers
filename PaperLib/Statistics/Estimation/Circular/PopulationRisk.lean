module

public import PaperLib.Statistics.Estimation.Circular.EnergyScore
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.Statistics.Estimation.Circular.ChordalFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Strict Propriety and Population Risk Recovery for Circular Energy Scores

This module establishes strict propriety of generalized circular energy scores
`PaperLib.Statistics.genCircEnergyScore PaperLib.Statistics.circularChordalDist β` across the
entire fractional exponent range `β ∈ (0, 2)` and proves Bayes-optimality and almost-sure
uniqueness of conditional distribution forecast kernels under the population risk
`PaperLib.Statistics.popGCESRisk`:

1. **Fractional-exponent Gaussian characteristic-function divergence (`β ∈ (0, 2)`)**: the Laplace
   integral representation `PaperLib.Statistics.rpow_eq_integral_one_sub_exp` of `c ^ α`
   (`α ∈ (0, 1)`), the Gaussian characteristic-function divergence representation
   `PaperLib.Statistics.expectedGenCircEnergyScore_circularChordalDist_sub_self_eq`, propriety
   `PaperLib.Statistics.genCircEnergyScore_circularChordalDist_proper`, and strict propriety
   `PaperLib.Statistics.genCircEnergyScore_circularChordalDist_strictlyProper` over probability
   measures on `PaperLib.Statistics.circleDomain`.
2. **Population risk disintegration and conditional kernel recovery**:
   `PaperLib.Statistics.popGCESRisk`, joint integrability and uniform boundedness under
   `ℙ = μX ⊗ₘ Q`, disintegration `PaperLib.Statistics.popGCESRisk_eq_integral`, excess-risk
   decomposition `PaperLib.Statistics.popGCESRisk_sub_self_eq`, the `β = 1` Fourier excess-risk
   series `PaperLib.Statistics.popGCESRisk_one_sub_self_eq_tsum`, Bayes-optimality
   `PaperLib.Statistics.popGCESRisk_self_le`, and `μX`-almost-sure uniqueness
   `PaperLib.Statistics.popGCESRisk_eq_iff_ae_eq`.

## Main declarations

- `PaperLib.Statistics.integrableOn_one_sub_exp_mul_rpow`,
  `PaperLib.Statistics.pos_integral_one_sub_exp_rpow`,
  `PaperLib.Statistics.rpow_eq_integral_one_sub_exp`: integrability, strict positivity of the
  normalizing constant, and fractional-power Laplace integral identity for `c ^ α` (`0 < α < 1`,
  `0 ≤ c`).
- `PaperLib.Statistics.expectedGenCircEnergyScore_circularChordalDist_sub_self_eq`,
  `PaperLib.Statistics.genCircEnergyScore_circularChordalDist_proper`,
  `PaperLib.Statistics.genCircEnergyScore_circularChordalDist_strictlyProper`: Gaussian
  characteristic-function divergence representation, propriety, and strict propriety for all
  `β ∈ (0, 2)`.
- `PaperLib.Statistics.popGCESRisk`, `PaperLib.Statistics.integrable_genCircEnergyScore_compProd`,
  `PaperLib.Statistics.abs_popGCESRisk_le`, `PaperLib.Statistics.popGCESRisk_eq_integral`,
  `PaperLib.Statistics.popGCESRisk_sub_self_eq`, `PaperLib.Statistics.popGCESRisk_self_le`,
  `PaperLib.Statistics.popGCESRisk_one_sub_self_eq_tsum`,
  `PaperLib.Statistics.popGCESRisk_eq_iff_ae_eq`: population GCES risk disintegration, excess-risk
  series, and almost-sure Bayes minimizer recovery.

## References

- T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
  Journal of the American Statistical Association **102** (2007), no. 477, 359–378,
  doi:10.1198/016214506000001437.
- K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley Series in Probability and
  Statistics, John Wiley & Sons, 1999, doi:10.1002/9780470316979.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ProbabilityTheory RealInnerProductSpace

namespace PaperLib.Statistics

/-! ### Fractional Strict Propriety for `β ∈ (0, 2)` -/

/-- Integrability on `(0, ∞)` of `t ↦ (1 - exp (-t * c)) * t ^ (-1 - α)` for `0 < α < 1` and
`0 ≤ c`, yielding finiteness of the normalizing constant `C_α` (at `c = 1`). -/
theorem integrableOn_one_sub_exp_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t * c)) * t ^ (-1 - α)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ c * t ^ (-α)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
    refine hint_rpow.mono_fun' ?_ ?_
    · refine (ContinuousOn.mul
          (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
            (continuousOn_id.neg.mul continuousOn_const)))
          (continuousOn_id.rpow_const fun t ht ↦ Or.inl ?_)).aestronglyMeasurable
        measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ht.1.ne'
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all volume fun t ht ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_pos : 0 < t := ht.1
      have hexp_le : Real.exp (-t * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_ge := Real.add_one_le_exp (-t * c)
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hexp_le)
        (Real.rpow_nonneg ht_pos.le _))]
      calc
        (1 - Real.exp (-t * c)) * t ^ (-1 - α)
          ≤ (t * c) * t ^ (-1 - α) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
        _ = c * (t ^ (1 : ℝ) * t ^ (-1 - α)) := by
            rw [Real.rpow_one]
            ring
        _ = c * t ^ (-α) := by
            rw [← Real.rpow_add ht_pos]
            ring_nf
  · refine (integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith) zero_lt_one).mono' ?_ ?_
    · refine (ContinuousOn.mul
          (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
            (continuousOn_id.neg.mul continuousOn_const)))
          (continuousOn_id.rpow_const fun t ht ↦ Or.inl
            (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume fun t ht ↦ ?_)
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hexp_pos : 0 < Real.exp (-t * c) := Real.exp_pos _
      have hexp_le : Real.exp (-t * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hexp_le)
        (Real.rpow_nonneg ht_pos.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith)

/-- Strict positivity of the normalizing Laplace integral
`C_α = ∫_{0}^{∞} (1 - exp (-s)) * s ^ (-1 - α) ds` for `0 < α < 1`. -/
theorem pos_integral_one_sub_exp_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α) := by
  have hint : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s)) * s ^ (-1 - α)) (Set.Ioi 0) := by
    simpa using integrableOn_one_sub_exp_mul_rpow hα0 hα1 zero_le_one
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ ↦ (1 - Real.exp (-s)) * s ^ (-1 - α) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume fun s hs ↦
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
        (Real.rpow_nonneg hs.le _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun s : ℝ ↦ (1 - Real.exp (-s)) * s ^ (-1 - α)) ∩ Set.Ioi 0 := by
    intro s hs
    refine ⟨?_, hs⟩
    rw [Function.mem_support]
    exact (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)))
      (Real.rpow_pos_of_pos hs _)).ne'
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)

/-- Integral scaling identity for fractional powers `c ^ α` (`0 < α`, `0 ≤ c`):
`∫_{0}^{∞} (1 - exp (-t * c)) * t ^ (-1 - α) dt = C_α * c ^ α`.

For `0 < α < 1`, both integrands are integrable (see `integrableOn_one_sub_exp_mul_rpow`) with
`0 < C_α` (see `pos_integral_one_sub_exp_rpow`). For `1 ≤ α`, the identity still holds as `0 = 0`
under the Bochner integral convention for non-integrable functions. -/
theorem rpow_eq_integral_one_sub_exp {α : ℝ} (hα0 : 0 < α) {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * c)) * t ^ (-1 - α)) =
      (∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α)) * c ^ α := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hchange := integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ (1 - Real.exp (-s)) * (s / c) ^ (-1 - α)) 0 hc_pos
    rw [mul_zero] at hchange
    have hfun : (fun t : ℝ ↦ (1 - Real.exp (-t * c)) * t ^ (-1 - α)) =
        fun t : ℝ ↦ (1 - Real.exp (-(c * t))) * ((c * t) / c) ^ (-1 - α) := by
      ext t
      rw [show -t * c = -(c * t) by ring, mul_div_cancel_left₀ t hc_pos.ne']
    rw [hfun, hchange]
    have hcongr :
        (∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * (s / c) ^ (-1 - α)) =
          ∫ s in Set.Ioi (0 : ℝ), c ^ (1 + α) * ((1 - Real.exp (-s)) * s ^ (-1 - α)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.div_rpow hs.out.le hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le,
        show -(-1 - α) = 1 + α by ring]
      ring
    rw [hcongr, integral_const_mul, smul_eq_mul]
    have hpow : c⁻¹ * c ^ (1 + α) = c ^ α := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc_pos]
      ring_nf
    calc
      c⁻¹ * (c ^ (1 + α) * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α))
        = (c⁻¹ * c ^ (1 + α)) * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α) := by
          ring
      _ = (∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α)) * c ^ α := by
          rw [hpow, mul_comm]

private lemma integrable_exp_neg_mul_dist_sq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2))
      (μ.prod ν) := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_circleEmbed.comp continuous_fst).dist
        (continuous_circleEmbed.comp continuous_snd)).pow 2))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all (μ.prod ν) fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

private lemma integral_exp_neg_mul_dist_sq (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ} (ht : 0 < t) :
    ((∫ θ, ∫ φ, Real.exp (-t * dist (circleEmbed θ) (circleEmbed φ) ^ 2) ∂Q ∂P : ℝ) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) *
          star (charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ))
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let μ₀ : Measure E := ProbabilityTheory.stdGaussian E
  let Φ : E × (ℝ × ℝ) → ℂ := fun q ↦
    Complex.exp (⟪Real.sqrt (2 * t) • q.1, circleEmbed q.2.1 - circleEmbed q.2.2⟫ * Complex.I)
  have hΦ_cont : Continuous Φ := by
    refine Complex.continuous_exp.comp (Continuous.mul (Complex.continuous_ofReal.comp ?_)
      continuous_const)
    exact Continuous.inner (continuous_fst.const_smul (Real.sqrt (2 * t)))
      ((continuous_circleEmbed.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_circleEmbed.comp (continuous_snd.comp continuous_snd)))
  have hΦ_int : Integrable Φ (μ₀.prod (P.prod Q)) :=
    Integrable.of_bound hΦ_cont.aestronglyMeasurable 1
      (ae_of_all (μ₀.prod (P.prod Q)) fun q ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hfub := integral_prod_symm Φ hΦ_int
  have hlhs_inner : ∀ p : ℝ × ℝ, (∫ ξ : E, Φ (ξ, p) ∂μ₀) =
      Complex.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) := by
    intro p
    let v : E := Real.sqrt (2 * t) • (circleEmbed p.1 - circleEmbed p.2)
    have hchar := ProbabilityTheory.charFun_stdGaussian (E := E) v
    rw [MeasureTheory.charFun_apply] at hchar
    have hinner : ∀ ξ : E,
        ⟪ξ, v⟫ = ⟪Real.sqrt (2 * t) • ξ, circleEmbed p.1 - circleEmbed p.2⟫ := by
      intro ξ
      simp only [v, real_inner_smul_left, real_inner_smul_right]
    simp_rw [hinner] at hchar
    have hnorm : -‖v‖ ^ 2 / 2 = -t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity), dist_eq_norm]
      ring
    have hnorm_c : (-(‖v‖ : ℂ) ^ 2 / 2) =
        -(t : ℂ) * (dist (circleEmbed p.1) (circleEmbed p.2) : ℂ) ^ 2 := by
      exact_mod_cast hnorm
    rw [hchar, hnorm_c]
  have hrhs_inner : ∀ ξ : E, (∫ p : ℝ × ℝ, Φ (ξ, p) ∂(P.prod Q)) =
      charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) *
        star (charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)) := by
    intro ξ
    let η : E := Real.sqrt (2 * t) • ξ
    have hsplit : (fun p : ℝ × ℝ ↦ Φ (ξ, p)) = fun p : ℝ × ℝ ↦
        Complex.exp (⟪circleEmbed p.1, η⟫ * Complex.I) *
          star (Complex.exp (⟪circleEmbed p.2, η⟫ * Complex.I)) := by
      ext p
      dsimp only [Φ]
      have hstar : star (Complex.exp (⟪circleEmbed p.2, η⟫ * Complex.I)) =
          Complex.exp (-⟪circleEmbed p.2, η⟫ * Complex.I) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp
      rw [hstar, ← Complex.exp_add]
      congr 1
      change (⟪η, circleEmbed p.1 - circleEmbed p.2⟫ : ℂ) * Complex.I = _
      rw [inner_sub_right, real_inner_comm η (circleEmbed p.1),
        real_inner_comm η (circleEmbed p.2)]
      push_cast
      ring
    rw [hsplit,
      integral_prod_mul (fun θ₁ : ℝ ↦ Complex.exp (⟪circleEmbed θ₁, η⟫ * Complex.I))
        (fun θ₂ : ℝ ↦ star (Complex.exp (⟪circleEmbed θ₂, η⟫ * Complex.I)))]
    have hmap : ∀ μ : Measure ℝ,
        (∫ θ, Complex.exp (⟪circleEmbed θ, η⟫ * Complex.I) ∂μ) =
          charFun (μ.map circleEmbed) η := by
      intro μ
      rw [MeasureTheory.charFun_apply, integral_map measurable_circleEmbed.aemeasurable]
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    rw [RCLike.star_def, integral_conj, ← RCLike.star_def, hmap P, hmap Q]
  have hfub_eq := (integral_prod Φ hΦ_int).symm.trans hfub
  simp_rw [hlhs_inner, hrhs_inner] at hfub_eq
  have hlhs_real :
      ((∫ θ, ∫ φ, Real.exp (-t * dist (circleEmbed θ) (circleEmbed φ) ^ 2) ∂Q ∂P : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, (Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) : ℂ)
          ∂(P.prod Q) := by
    rw [← integral_prod _ (integrable_exp_neg_mul_dist_sq P Q ht.le)]
    exact (integral_ofReal
      (f := fun p : ℝ × ℝ ↦ Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2))).symm
  have hcast :
      (∫ p : ℝ × ℝ, (Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) : ℂ)
        ∂(P.prod Q)) =
      ∫ p : ℝ × ℝ, Complex.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2)
        ∂(P.prod Q) := by
    refine integral_congr_ae (ae_of_all (P.prod Q) fun p ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  exact (hlhs_real.trans hcast).trans hfub_eq.symm

private abbrev circChar (μ : Measure ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  charFun (μ.map circleEmbed) (Real.sqrt (2 * t) • ξ)

private abbrev stdGauss2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))

private lemma continuous_charFun_sqrt_smul (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ circChar μ q.1 q.2) := by
  have : IsFiniteMeasure (μ.map circleEmbed) := Measure.isFiniteMeasure_map μ circleEmbed
  exact continuous_charFun.comp
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).smul continuous_snd)

private lemma continuous_charFun_sqrt_smul_right (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Continuous (circChar μ t) :=
  (continuous_charFun_sqrt_smul μ).comp ((continuous_const (y := t)).prodMk continuous_id)

private lemma continuous_charFun_sqrt_smul_left (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t : ℝ ↦ circChar μ t ξ) :=
  (continuous_charFun_sqrt_smul μ).comp (continuous_id.prodMk (continuous_const (y := ξ)))

private lemma integrable_charFun_mul_star (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (fun ξ ↦ circChar μ t ξ * star (circChar ν t ξ)) stdGauss2 := by
  have h1 := continuous_charFun_sqrt_smul_right μ t
  have h2 := continuous_charFun_sqrt_smul_right ν t
  refine Integrable.of_bound (h1.mul (continuous_star.comp h2)).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_star]
  have hμ1 := norm_charFun_le_one (μ := μ.map circleEmbed) (Real.sqrt (2 * t) • ξ)
  have hν1 := norm_charFun_le_one (μ := ν.map circleEmbed) (Real.sqrt (2 * t) • ξ)
  exact (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans (by linarith)

private lemma integrable_norm_sq_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun ξ ↦ ‖circChar μ t ξ‖ ^ 2) stdGauss2 := by
  have h1 := continuous_charFun_sqrt_smul_right μ t
  refine Integrable.of_bound ((continuous_norm.comp h1).pow 2).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖circChar μ t ξ‖ ≤ 1 := norm_charFun_le_one _
  nlinarith [norm_nonneg (circChar μ t ξ)]

private lemma abs_one_sub_re_integral_charFun_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    |1 - (∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2).re| ≤
      1 - Real.exp (-t * 4) := by
  have hre_eq : (∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2).re =
      ∫ p : ℝ × ℝ, Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ∂(μ.prod ν) := by
    have h := congr_arg Complex.re (integral_exp_neg_mul_dist_sq μ ν ht)
    rw [integral_prod _ (integrable_exp_neg_mul_dist_sq μ ν ht.le)]
    simpa [circChar, stdGauss2] using h.symm
  rw [hre_eq]
  have hexp_int := integrable_exp_neg_mul_dist_sq μ ν ht.le
  have hlower : Real.exp (-t * 4) ≤
      ∫ p : ℝ × ℝ, Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ∂(μ.prod ν) := by
    calc
      Real.exp (-t * 4) = ∫ _ : ℝ × ℝ, Real.exp (-t * 4) ∂(μ.prod ν) := by simp
      _ ≤ ∫ p : ℝ × ℝ, Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2)
          ∂(μ.prod ν) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hexp_int
          (ae_of_all _ fun p ↦ ?_)
        have hdist_le : dist (circleEmbed p.1) (circleEmbed p.2) ^ 2 ≤ 4 := by
          have hd := circularChordalDist_le_two p.1 p.2
          rw [circularChordalDist_def] at hd
          nlinarith [dist_nonneg (x := circleEmbed p.1) (y := circleEmbed p.2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
  have hupper : (∫ p : ℝ × ℝ,
      Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ∂(μ.prod ν)) ≤ 1 := by
    calc
      ∫ p : ℝ × ℝ, Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ∂(μ.prod ν)
        ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μ.prod ν) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (integrable_const _)
            (ae_of_all _ fun p ↦ Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))
      _ = 1 := by simp
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma integral_norm_sq_charFun_sub_eq (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    (1 - (∫ ξ, circChar P t ξ * star (circChar Q t ξ) ∂stdGauss2).re) -
      (1 / 2 : ℝ) * (1 - (∫ ξ, circChar P t ξ * star (circChar P t ξ) ∂stdGauss2).re) -
      (1 / 2 : ℝ) * (1 - (∫ ξ, circChar Q t ξ * star (circChar Q t ξ) ∂stdGauss2).re) =
      (1 / 2 : ℝ) * ∫ ξ, ‖circChar P t ξ - circChar Q t ξ‖ ^ 2 ∂stdGauss2 := by
  have hPQ_re : (∫ ξ, circChar P t ξ * star (circChar Q t ξ) ∂stdGauss2).re =
      ∫ ξ, (circChar P t ξ * star (circChar Q t ξ)).re ∂stdGauss2 :=
    (Complex.reCLM.integral_comp_comm (integrable_charFun_mul_star P Q t)).symm
  have hdiag_re : ∀ μ : Measure ℝ, [IsProbabilityMeasure μ] →
      (∫ ξ, circChar μ t ξ * star (circChar μ t ξ) ∂stdGauss2).re =
      ∫ ξ, ‖circChar μ t ξ‖ ^ 2 ∂stdGauss2 := by
    intro μ _
    have h := (Complex.reCLM.integral_comp_comm (integrable_charFun_mul_star μ μ t)).symm
    simp only [Complex.reCLM_apply] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint_re : Integrable (fun ξ ↦ (circChar P t ξ * star (circChar Q t ξ)).re) stdGauss2 :=
    Complex.reCLM.integrable_comp (integrable_charFun_mul_star P Q t)
  rw [hPQ_re, hdiag_re P, hdiag_re Q]
  have hlin :
      (∫ ξ, ‖circChar P t ξ‖ ^ 2 ∂stdGauss2) -
      2 * (∫ ξ, (circChar P t ξ * star (circChar Q t ξ)).re ∂stdGauss2) +
      (∫ ξ, ‖circChar Q t ξ‖ ^ 2 ∂stdGauss2) =
      ∫ ξ, ‖circChar P t ξ - circChar Q t ξ‖ ^ 2 ∂stdGauss2 := by
    have hs1 := (integral_sub (integrable_norm_sq_charFun P t) (hint_re.const_mul 2)).symm
    have hs2 := (integral_add ((integrable_norm_sq_charFun P t).sub (hint_re.const_mul 2))
      (integrable_norm_sq_charFun Q t)).symm
    simp only [Pi.sub_apply] at hs2
    rw [← integral_const_mul 2, hs1, hs2]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [norm_sub_sq_real]
    simp
    ring
  linarith

/-- Gaussian characteristic-function divergence representation of
`expectedGenCircEnergyScore circularChordalDist β P Q -
expectedGenCircEnergyScore circularChordalDist β Q Q` for all `β ∈ (0, 2)` and probability
measures `P, Q`. -/
theorem expectedGenCircEnergyScore_circularChordalDist_sub_self_eq (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    expectedGenCircEnergyScore circularChordalDist β P Q -
        expectedGenCircEnergyScore circularChordalDist β Q Q =
      (1 / (2 * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - β / 2))) *
        ∫ t in Set.Ioi (0 : ℝ),
          (∫ ξ : EuclideanSpace ℝ (Fin 2),
            ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
              charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ^ 2
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))) *
          t ^ (-1 - β / 2) := by
  set α : ℝ := β / 2 with hα_def
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by linarith [hα_def]
  set Cα : ℝ := ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - α)
  have hCα_pos : 0 < Cα := pos_integral_one_sub_exp_rpow hα0 hα1
  have hpair : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∫ θ, ∫ φ, circularChordalDist θ φ ^ β ∂ν ∂μ) =
        Cα⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          (1 - (∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2).re) * t ^ (-1 - α) := by
    intro μ ν _ _
    let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      (1 - Real.exp (-q.1 * dist (circleEmbed q.2.1) (circleEmbed q.2.2) ^ 2)) *
        q.1 ^ (-1 - α)
    have hF_meas : Measurable F := by
      refine Measurable.mul ?_ ((measurable_id.comp measurable_fst).pow_const _)
      refine measurable_const.sub (Real.continuous_exp.measurable.comp ?_)
      exact measurable_fst.neg.mul
        (((continuous_circleEmbed.comp (continuous_fst.comp continuous_snd)).dist
          (continuous_circleEmbed.comp
            (continuous_snd.comp continuous_snd))).measurable.pow_const 2)
    have hF_bound_pt : ∀ {t : ℝ}, 0 < t → ∀ p : ℝ × ℝ,
        ‖F (t, p)‖ ≤ (1 - Real.exp (-t * 4)) * t ^ (-1 - α) := by
      intro t ht p
      have hdist_le : dist (circleEmbed p.1) (circleEmbed p.2) ^ 2 ≤ 4 := by
        have hd := circularChordalDist_le_two p.1 p.2
        rw [circularChordalDist_def] at hd
        nlinarith [dist_nonneg (x := circleEmbed p.1) (y := circleEmbed p.2)]
      have hexp_ge : Real.exp (-t * 4) ≤
          Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp_le1 : Real.exp (-t * dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hexp_le1) (Real.rpow_nonneg ht.le _))]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
    have hF_int : Integrable F ((volume.restrict (Set.Ioi 0)).prod (μ.prod ν)) := by
      rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine ae_of_all volume fun t ht ↦ Integrable.of_bound
          (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          ((1 - Real.exp (-t * 4)) * t ^ (-1 - α))
          (ae_of_all (μ.prod ν) fun p ↦ hF_bound_pt ht.out p)
      · refine (integrableOn_one_sub_exp_mul_rpow hα0 hα1 (c := 4) (by norm_num)).mono' ?_ ?_
        · exact (StronglyMeasurable.integral_prod_right
            hF_meas.norm.stronglyMeasurable).aestronglyMeasurable
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume fun t ht ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc
            ∫ p : ℝ × ℝ, ‖F (t, p)‖ ∂(μ.prod ν)
              ≤ ∫ _ : ℝ × ℝ, (1 - Real.exp (-t * 4)) * t ^ (-1 - α) ∂(μ.prod ν) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                  (ae_of_all _ fun p ↦ hF_bound_pt ht.out p)
            _ = (1 - Real.exp (-t * 4)) * t ^ (-1 - α) := by simp
    have hfub_eq := (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
    have hlhs : (∫ p : ℝ × ℝ, (∫ t in Set.Ioi (0 : ℝ), F (t, p)) ∂(μ.prod ν)) =
        Cα * ∫ θ, ∫ φ, circularChordalDist θ φ ^ β ∂ν ∂μ := by
      have hpt : ∀ p : ℝ × ℝ, (∫ t in Set.Ioi (0 : ℝ), F (t, p)) =
          Cα * circularChordalDist p.1 p.2 ^ β := by
        intro p
        have hr := rpow_eq_integral_one_sub_exp hα0
          (sq_nonneg (dist (circleEmbed p.1) (circleEmbed p.2)))
        have hpow : (dist (circleEmbed p.1) (circleEmbed p.2) ^ 2) ^ α =
            circularChordalDist p.1 p.2 ^ β := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
          simp only [hα_def, circularChordalDist_def]
          ring_nf
        simpa [F, Cα, hpow] using hr
      simp_rw [hpt, integral_const_mul]
      congr 1
      refine integral_prod _ (Integrable.of_bound
        (measurable_circularChordalDist.pow_const β).aestronglyMeasurable ((2 : ℝ) ^ β)
        (ae_of_all (μ.prod ν) fun p ↦ ?_))
      rw [Real.norm_of_nonneg (circularChordalDist_rpow_nonneg β p.1 p.2)]
      exact circularChordalDist_rpow_le hβ0.le p.1 p.2
    have hrhs : (∫ t in Set.Ioi (0 : ℝ), ∫ p : ℝ × ℝ, F (t, p) ∂(μ.prod ν)) =
        ∫ t in Set.Ioi (0 : ℝ),
          (1 - (∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2).re) * t ^ (-1 - α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [F, integral_mul_const]
      congr 1
      have hexp_int := integrable_exp_neg_mul_dist_sq μ ν ht.out.le
      rw [integral_sub (integrable_const _) hexp_int]
      simp only [integral_const, probReal_univ, one_smul]
      congr 1
      rw [integral_prod _ hexp_int]
      have hre := congr_arg Complex.re (integral_exp_neg_mul_dist_sq μ ν ht.out)
      simpa [circChar, stdGauss2] using hre
    rw [hrhs, hlhs] at hfub_eq
    field_simp [hCα_pos.ne']
    linarith [hfub_eq]
  rw [expectedGenCircEnergyScore_eq_sub _ _ P Q
      (integrable_integral_circularChordalDist_rpow P Q hβ0.le),
    expectedGenCircEnergyScore_eq_sub _ _ Q Q
      (integrable_integral_circularChordalDist_rpow Q Q hβ0.le)]
  have hswap : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∫ θ, ∫ φ, circularChordalDist φ θ ^ β ∂μ ∂ν) =
        ∫ φ, ∫ θ, circularChordalDist φ θ ^ β ∂ν ∂μ := by
    intro μ ν _ _
    refine (integral_integral_swap (Integrable.of_bound
      (measurable_circularChordalDist.pow_const β).aestronglyMeasurable ((2 : ℝ) ^ β)
      (ae_of_all (μ.prod ν) fun p ↦ ?_))).symm
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (circularChordalDist_rpow_nonneg β p.1 p.2)]
    exact circularChordalDist_rpow_le hβ0.le p.1 p.2
  rw [hswap P Q, hswap Q Q, hpair P Q, hpair P P, hpair Q Q]
  have halg : ∀ x y z : ℝ,
      Cα⁻¹ * x - (1 / 2 : ℝ) * (Cα⁻¹ * y) - (Cα⁻¹ * z - (1 / 2 : ℝ) * (Cα⁻¹ * z)) =
      Cα⁻¹ * (x - (1 / 2 : ℝ) * y - (1 / 2 : ℝ) * z) := fun x y z ↦ by ring
  rw [halg]
  have hint_outer : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      IntegrableOn (fun t : ℝ ↦
        (1 - (∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2).re) * t ^ (-1 - α))
        (Set.Ioi 0) := by
    intro μ ν _ _
    refine (integrableOn_one_sub_exp_mul_rpow hα0 hα1 (c := 4) (by norm_num)).mono' ?_ ?_
    · have hcont_char : Continuous (fun t : ℝ ↦
          ∫ ξ, circChar μ t ξ * star (circChar ν t ξ) ∂stdGauss2) := by
        refine continuous_of_dominated (μ := stdGauss2)
          (F := fun t ξ ↦ circChar μ t ξ * star (circChar ν t ξ))
          (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
        · intro t
          exact (integrable_charFun_mul_star μ ν t).aestronglyMeasurable
        · intro t
          refine ae_of_all stdGauss2 fun ξ ↦ ?_
          rw [norm_mul, norm_star]
          have hμ1 := norm_charFun_le_one (μ := μ.map circleEmbed) (Real.sqrt (2 * t) • ξ)
          have hν1 := norm_charFun_le_one (μ := ν.map circleEmbed) (Real.sqrt (2 * t) • ξ)
          exact (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans (by linarith)
        · refine ae_of_all stdGauss2 fun ξ ↦ ?_
          exact (continuous_charFun_sqrt_smul_left μ ξ).mul
            (continuous_star.comp (continuous_charFun_sqrt_smul_left ν ξ))
      exact (ContinuousOn.mul
        (continuousOn_const.sub (Complex.continuous_re.comp hcont_char).continuousOn)
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.out.ne')).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume fun t ht ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _)]
      exact mul_le_mul_of_nonneg_right (abs_one_sub_re_integral_charFun_le μ ν ht.out)
        (Real.rpow_nonneg ht.out.le _)
  have h1 := hint_outer P Q
  have h2 := (hint_outer P P).const_mul (1 / 2 : ℝ)
  have h3 := (hint_outer Q Q).const_mul (1 / 2 : ℝ)
  have hs1 := (integral_sub h1 h2).symm
  have hs2 := (integral_sub (h1.sub h2) h3).symm
  simp only [Pi.sub_apply] at hs2
  rw [← integral_const_mul (1 / 2 : ℝ), ← integral_const_mul (1 / 2 : ℝ), hs1, hs2]
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ),
        ((1 - (∫ ξ, circChar P t ξ * star (circChar Q t ξ) ∂stdGauss2).re) * t ^ (-1 - α) -
        (1 / 2 : ℝ) * ((1 - (∫ ξ, circChar P t ξ * star (circChar P t ξ) ∂stdGauss2).re) *
          t ^ (-1 - α))) -
        (1 / 2 : ℝ) * ((1 - (∫ ξ, circChar Q t ξ * star (circChar Q t ξ) ∂stdGauss2).re) *
          t ^ (-1 - α))) =
      ∫ t in Set.Ioi (0 : ℝ),
        (1 / 2 : ℝ) * ((∫ ξ, ‖circChar P t ξ - circChar Q t ξ‖ ^ 2 ∂stdGauss2) *
          t ^ (-1 - α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcomb := congr_arg (· * t ^ (-1 - α)) (integral_norm_sq_charFun_sub_eq P Q t)
    linarith
  rw [hcongr, integral_const_mul]
  ring

private lemma isOpenPosMeasure_stdGaussian_fin2 :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).IsOpenPosMeasure := by
  have : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have : (Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure _
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).isOpenPosMeasure_map
    (WithLp.toLp_surjective 2)

/-- Propriety of `genCircEnergyScore circularChordalDist β` for all `β ∈ (0, 2)`:
`S_{d_c, β}(Q, Q) ≤ S_{d_c, β}(P, Q)` for all probability measures `P, Q`. -/
theorem genCircEnergyScore_circularChordalDist_proper (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    expectedGenCircEnergyScore circularChordalDist β Q Q ≤
      expectedGenCircEnergyScore circularChordalDist β P Q := by
  rw [← sub_nonneg, expectedGenCircEnergyScore_circularChordalDist_sub_self_eq P Q hβ0 hβ2]
  have hC_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - β / 2) :=
    pos_integral_one_sub_exp_rpow (by positivity) (by linarith)
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.rpow_nonneg ht.out.le _)

/-- Strict propriety of `genCircEnergyScore circularChordalDist β` for all `β ∈ (0, 2)` over Borel
probability measures on `[0, 2π)`: `S_{d_c, β}(P, Q) = S_{d_c, β}(Q, Q) ↔ P = Q`. -/
theorem genCircEnergyScore_circularChordalDist_strictlyProper {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P circleDomainᶜ = 0) (hQ : Q circleDomainᶜ = 0)
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    expectedGenCircEnergyScore circularChordalDist β P Q =
      expectedGenCircEnergyScore circularChordalDist β Q Q ↔ P = Q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let μ₀ : Measure E := ProbabilityTheory.stdGaussian E
  have : μ₀.IsOpenPosMeasure := isOpenPosMeasure_stdGaussian_fin2
  have : IsFiniteMeasure (P.map circleEmbed) := Measure.isFiniteMeasure_map P circleEmbed
  have : IsFiniteMeasure (Q.map circleEmbed) := Measure.isFiniteMeasure_map Q circleEmbed
  rw [← sub_eq_zero, expectedGenCircEnergyScore_circularChordalDist_sub_self_eq P Q hβ0 hβ2,
    mul_eq_zero] at heq
  have hC_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-1 - β / 2) :=
    pos_integral_one_sub_exp_rpow (by positivity) (by linarith)
  have hpre_ne : (1 / (2 * ∫ s in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-s)) * s ^ (-1 - β / 2)) : ℝ) ≠ 0 := by positivity
  let Φ : ℝ → ℝ := fun t ↦
    (∫ ξ : E, ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
      charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ^ 2 ∂μ₀) * t ^ (-1 - β / 2)
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), Φ t = 0 := heq.resolve_left hpre_ne
  have hΦ_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Φ t := fun t ht ↦
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.rpow_nonneg ht.out.le _)
  have hΦ_cont : ContinuousOn Φ (Set.Ioi (0 : ℝ)) := by
    have hcont_int : Continuous (fun t : ℝ ↦ ∫ ξ : E,
        ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
          charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ^ 2 ∂μ₀) := by
      refine continuous_of_dominated (μ := μ₀)
        (F := fun (t : ℝ) (ξ : E) ↦
          ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
            charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ^ 2)
        (bound := fun _ ↦ (4 : ℝ)) ?_ ?_ (integrable_const 4) ?_
      · intro t
        exact ((continuous_norm.comp
          ((continuous_charFun_sqrt_smul_right P t).sub
            (continuous_charFun_sqrt_smul_right Q t))).pow 2).aestronglyMeasurable
      · intro t
        refine ae_of_all μ₀ fun ξ ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hP_le := norm_charFun_le_one (μ := P.map circleEmbed) (Real.sqrt (2 * t) • ξ)
        have hQ_le := norm_charFun_le_one (μ := Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)
        have h12 : ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
            charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        nlinarith [norm_nonneg (charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
          charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ))]
      · refine ae_of_all μ₀ fun ξ ↦ ?_
        exact (continuous_norm.comp
          ((continuous_charFun_sqrt_smul_left P ξ).sub
            (continuous_charFun_sqrt_smul_left Q ξ))).pow 2
    exact hcont_int.continuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦
      Or.inl ht.out.ne')
  have hΦ_int : IntegrableOn Φ (Set.Ioi (0 : ℝ)) := by
    have hM_int : IntegrableOn (fun t : ℝ ↦ 4 * ((1 - Real.exp (-t * 4)) * t ^ (-1 - β / 2)))
        (Set.Ioi 0) :=
      (integrableOn_one_sub_exp_mul_rpow (by positivity) (by linarith)
        (c := 4) (by norm_num)).const_mul 4
    refine hM_int.mono' (hΦ_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ_nonneg t ht)]
    have hcomb := integral_norm_sq_charFun_sub_eq P Q t
    have hPQ_b := le_trans (le_abs_self _) (abs_one_sub_re_integral_charFun_le P Q ht.out)
    have hPP_b := le_trans (neg_le_abs _) (abs_one_sub_re_integral_charFun_le P P ht.out)
    have hQQ_b := le_trans (neg_le_abs _) (abs_one_sub_re_integral_charFun_le Q Q ht.out)
    have hle_inner :
        (∫ ξ : E, ‖charFun (P.map circleEmbed) (Real.sqrt (2 * t) • ξ) -
          charFun (Q.map circleEmbed) (Real.sqrt (2 * t) • ξ)‖ ^ 2 ∂μ₀) ≤
        4 * (1 - Real.exp (-t * 4)) := by
      dsimp only [μ₀, E]
      linarith
    calc
      Φ t ≤ (4 * (1 - Real.exp (-t * 4))) * t ^ (-1 - β / 2) :=
        mul_le_mul_of_nonneg_right hle_inner (Real.rpow_nonneg ht.out.le _)
      _ = 4 * ((1 - Real.exp (-t * 4)) * t ^ (-1 - β / 2)) := by ring
  have hae_zero : Φ =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume hΦ_nonneg))
      hΦ_int).mp hint_eq
  have hhalf : Φ (1 / 2) = 0 := by
    by_contra hne
    have hcont_at : ContinuousAt Φ (1 / 2) :=
      (hΦ_cont (1 / 2) (by norm_num)).continuousAt (Ioi_mem_nhds (by norm_num))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont_at.eventually_ne hne)
    set δ : ℝ := min ε (1 / 4)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hIoo_sub_Ioi : Set.Ioo (1 / 2 - δ) (1 / 2 + δ) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      exact Set.mem_Ioi.mpr (by linarith [ht.1])
    have hIoo_sub_ne : Set.Ioo (1 / 2 - δ) (1 / 2 + δ) ⊆ {t : ℝ | Φ t ≠ 0} := by
      intro t ht
      have hδ_le : δ ≤ ε := min_le_left _ _
      have hdist : dist t (1 / 2 : ℝ) < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hball hdist
    have hmeas_zero : (volume.restrict (Set.Ioi 0)) (Set.Ioo (1 / 2 - δ) (1 / 2 + δ)) = 0 :=
      measure_mono_null hIoo_sub_ne (ae_iff.mp hae_zero)
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hIoo_sub_Ioi, Real.volume_Ioo] at hmeas_zero
    have hpos_len : 0 < (1 / 2 + δ) - (1 / 2 - δ) := by linarith
    exact (ENNReal.ofReal_pos.mpr hpos_len).ne' hmeas_zero
  dsimp only [Φ] at hhalf
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one] at hhalf
  simp only [one_smul] at hhalf
  have hrpow_ne : ((1 / 2 : ℝ) ^ (-1 - β / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hint_half : ∫ ξ : E, ‖charFun (P.map circleEmbed) ξ - charFun (Q.map circleEmbed) ξ‖ ^ 2
      ∂μ₀ = 0 :=
    (mul_eq_zero.mp hhalf).resolve_right hrpow_ne
  let f : E → ℝ := fun ξ ↦ ‖charFun (P.map circleEmbed) ξ - charFun (Q.map circleEmbed) ξ‖ ^ 2
  have hf_cont : Continuous f :=
    (continuous_norm.comp (continuous_charFun.sub continuous_charFun)).pow 2
  have hf_int : Integrable f μ₀ := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable 4 (ae_of_all μ₀ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hP_le := norm_charFun_le_one (μ := P.map circleEmbed) ξ
    have hQ_le := norm_charFun_le_one (μ := Q.map circleEmbed) ξ
    have h12 : ‖charFun (P.map circleEmbed) ξ - charFun (Q.map circleEmbed) ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (charFun (P.map circleEmbed) ξ - charFun (Q.map circleEmbed) ξ)]
  have hchar_eq : charFun (P.map circleEmbed) = charFun (Q.map circleEmbed) := by
    ext ξ
    by_contra hne
    have hf_ne : f ξ ≠ 0 := by
      simp only [f, ne_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
      exact hne
    have hpos := integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
      (fun x ↦ sq_nonneg _) hf_ne
    exact hpos.ne' hint_half
  exact eq_of_map_circleEmbed_eq hP hQ (Measure.ext_of_charFun hchar_eq)

/-! ### Population Risk Disintegration and Conditional Kernel Recovery -/

/-- Population expected generalized circular energy score (GCES) risk of a conditional forecast
kernel `P : Kernel 𝒳 ℝ` under joint law `μ : Measure (𝒳 × ℝ)`:
`R_{d_c, β}(P) := ∫ z, ES_{d_c, β}(P_{z.1}, z.2) dμ(z)`. -/
def popGCESRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : ProbabilityTheory.Kernel 𝒳 ℝ) (β : ℝ) (μ : Measure (𝒳 × ℝ)) : ℝ :=
  ∫ z, genCircEnergyScore circularChordalDist β (P z.1) z.2 ∂μ

/-- Unfolding lemma for `PaperLib.Statistics.popGCESRisk`. -/
theorem popGCESRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : ProbabilityTheory.Kernel 𝒳 ℝ) (β : ℝ) (μ : Measure (𝒳 × ℝ)) :
    popGCESRisk P β μ =
      ∫ z, genCircEnergyScore circularChordalDist β (P z.1) z.2 ∂μ := by
  rfl

/-- Under the zero joint measure, `popGCESRisk` vanishes identically. -/
@[simp]
theorem popGCESRisk_zero {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : ProbabilityTheory.Kernel 𝒳 ℝ) (β : ℝ) :
    popGCESRisk P β 0 = 0 := by
  simp [popGCESRisk_def]

/-- Joint integrability of `(x, θ) ↦ ES_{d_c, β}(P_x, θ)` under `μX ⊗ₘ Q` for `0 ≤ β`. -/
theorem integrable_genCircEnergyScore_compProd {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsFiniteMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun z : 𝒳 × ℝ ↦ genCircEnergyScore circularChordalDist β (P z.1) z.2)
      (μX ⊗ₘ Q) := by
  refine Integrable.of_bound
    (measurable_genCircEnergyScore_circularChordalDist_kernel β P).aestronglyMeasurable
    (3 / 2 * (2 : ℝ) ^ β) (ae_of_all (μX ⊗ₘ Q) fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_genCircEnergyScore_circularChordalDist_le (P z.1) hβ z.2

/-- Finiteness and uniform bound `|R_{d_c, β}(P)| ≤ (3 / 2) * 2 ^ β` under `μ = μX ⊗ₘ Q`
for `0 ≤ β`. -/
theorem abs_popGCESRisk_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    |popGCESRisk P β μ| ≤ 3 / 2 * (2 : ℝ) ^ β := by
  subst hμ
  rw [popGCESRisk_def]
  calc
    |∫ z, genCircEnergyScore circularChordalDist β (P z.1) z.2 ∂(μX ⊗ₘ Q)|
      ≤ ∫ z, |genCircEnergyScore circularChordalDist β (P z.1) z.2| ∂(μX ⊗ₘ Q) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : 𝒳 × ℝ, 3 / 2 * (2 : ℝ) ^ β ∂(μX ⊗ₘ Q) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun z ↦ abs_genCircEnergyScore_circularChordalDist_le (P z.1) hβ z.2)
    _ = 3 / 2 * (2 : ℝ) ^ β := by simp

/-- Disintegration of the population GCES risk under `μ = μX ⊗ₘ Q`:
`R_{d_c, β}(P) = ∫ x, S_{d_c, β}(P_x, Q_x) dμX(x)`. -/
theorem popGCESRisk_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsFiniteMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    popGCESRisk P β μ =
      ∫ x, expectedGenCircEnergyScore circularChordalDist β (P x) (Q x) ∂μX := by
  subst hμ
  rw [popGCESRisk_def,
    Measure.integral_compProd (integrable_genCircEnergyScore_compProd μX P Q hβ)]
  simp_rw [expectedGenCircEnergyScore_def]

/-- Excess population GCES risk identity under disintegration `μ = μX ⊗ₘ Q`:
`R_{d_c, β}(P) - R_{d_c, β}(Q) = ∫ x, (S_{d_c, β}(P_x, Q_x) - S_{d_c, β}(Q_x, Q_x)) dμX(x)`. -/
theorem popGCESRisk_sub_self_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    popGCESRisk P β μ - popGCESRisk Q β μ =
      ∫ x, (expectedGenCircEnergyScore circularChordalDist β (P x) (Q x) -
        expectedGenCircEnergyScore circularChordalDist β (Q x) (Q x)) ∂μX := by
  have hint_P : Integrable
      (fun x ↦ expectedGenCircEnergyScore circularChordalDist β (P x) (Q x)) μX := by
    simpa [expectedGenCircEnergyScore_def] using
      (integrable_genCircEnergyScore_compProd μX P Q hβ).integral_compProd
  have hint_Q : Integrable
      (fun x ↦ expectedGenCircEnergyScore circularChordalDist β (Q x) (Q x)) μX := by
    simpa [expectedGenCircEnergyScore_def] using
      (integrable_genCircEnergyScore_compProd μX Q Q hβ).integral_compProd
  rw [popGCESRisk_eq_integral μX P Q hβ hμ, popGCESRisk_eq_integral μX Q Q hβ hμ,
    integral_sub hint_P hint_Q]

/-- Bayes-optimality of the true conditional distribution kernel `Q` under GCES risk for
`β ∈ (0, 2)`: `R_{d_c, β}(Q) ≤ R_{d_c, β}(P)`. -/
theorem popGCESRisk_self_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    popGCESRisk Q β μ ≤ popGCESRisk P β μ := by
  rw [← sub_nonneg, popGCESRisk_sub_self_eq μX P Q hβ0.le hμ]
  exact integral_nonneg fun x ↦
    sub_nonneg.mpr (genCircEnergyScore_circularChordalDist_proper (P x) (Q x) hβ0 hβ2)

/-- Fourier–Parseval series identity for the excess population chordal energy risk at `β = 1`. -/
theorem popGCESRisk_one_sub_self_eq_tsum {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    popGCESRisk P 1 μ - popGCESRisk Q 1 μ =
      (4 / Real.pi) * ∑' k : ℕ,
        (∫ x, ‖circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1)‖ ^ 2 ∂μX) /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  rw [popGCESRisk_sub_self_eq μX P Q zero_le_one hμ]
  simp_rw [← expectedChordalCircEnergyScore_def,
    expectedChordalCircEnergyScore_sub_self_eq_tsum_nat]
  rw [integral_const_mul]
  congr 1
  let F : ℕ → 𝒳 → ℝ := fun k x ↦
    ‖circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1)‖ ^ 2 /
      (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)
  have hF_meas : ∀ k : ℕ, Measurable (F k) := by
    intro k
    have hm : ∀ K : ProbabilityTheory.Kernel 𝒳 ℝ, [ProbabilityTheory.IsSFiniteKernel K] →
        Measurable (fun x : 𝒳 ↦ circTrigMoment (K x) (k + 1)) := by
      intro K _
      simp_rw [circTrigMoment_def]
      exact (StronglyMeasurable.integral_kernel (κ := K)
        (by fun_prop : Continuous
          (fun θ : ℝ ↦
            Complex.exp (Complex.I * ((k + 1 : ℕ) : ℤ) * θ))).stronglyMeasurable).measurable
    exact ((hm P).sub (hm Q)).norm.pow_const 2 |>.div_const _
  have hF_nonneg : ∀ (k : ℕ) (x : 𝒳), 0 ≤ F k x := by
    intro k x
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact div_nonneg (sq_nonneg _) (by nlinarith)
  have hF_bound : ∀ (k : ℕ) (x : 𝒳),
      F k x ≤ 4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ := by
    intro k x
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have h12 : ‖circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1)‖ ≤ 2 := by
      calc
        ‖circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1)‖
          ≤ ‖circTrigMoment (P x) (k + 1)‖ + ‖circTrigMoment (Q x) (k + 1)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simpa using norm_circTrigMoment_le (P x) (k + 1))
            (by simpa using norm_circTrigMoment_le (Q x) (k + 1))
        _ = 2 := by norm_num
    have hsq : ‖circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (circTrigMoment (P x) (k + 1) - circTrigMoment (Q x) (k + 1))]
    dsimp only [F]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hden.le)
  have hF_int : ∀ k : ℕ, Integrable (F k) μX := by
    intro k
    refine Integrable.of_bound (hF_meas k).aestronglyMeasurable
      (4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹) (ae_of_all μX fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hF_nonneg k x)]
    exact hF_bound k x
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μX) := by
    have h0 : Summable (fun r : ℤ ↦ |-4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))|) := by
      refine (hasSum_circularChordalDist_cos 0 0).summable.abs.congr fun r ↦ ?_
      simp
    have h1 : Summable (fun k : ℕ ↦ |-4 / (Real.pi * (4 * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 - 1))|) :=
      (h0.comp_injective Nat.cast_injective).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ norm_nonneg (F k x))
      (fun k ↦ ?_) (h1.mul_left Real.pi)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hcoeff : Real.pi * |-4 / (Real.pi * (4 * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 - 1))| =
        4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ := by
      simp only [Int.cast_natCast, neg_div, abs_neg, abs_of_pos (by positivity :
        0 < 4 / (Real.pi * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)))]
      field_simp [Real.pi_ne_zero, hden.ne']
    rw [hcoeff]
    calc
      ∫ x, ‖F k x‖ ∂μX = ∫ x, F k x ∂μX :=
        integral_congr_ae (ae_of_all μX fun x ↦ Real.norm_of_nonneg (hF_nonneg k x))
      _ ≤ ∫ _ : 𝒳, 4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ ∂μX :=
        integral_mono_of_nonneg (ae_of_all μX fun x ↦ hF_nonneg k x) (integrable_const _)
          (ae_of_all μX fun x ↦ hF_bound k x)
      _ = 4 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ := by simp
  rw [(integral_tsum_of_summable_integral_norm hF_int hF_sum).symm]
  refine tsum_congr fun k ↦ integral_div _ _

/-- Almost-sure uniqueness of the Bayes-optimal conditional distribution kernel `Q` under GCES
risk for `β ∈ (0, 2)`: `R_{d_c, β}(P) = R_{d_c, β}(Q) ↔ ∀ᵐ x ∂μX, P x = Q x`. -/
theorem popGCESRisk_eq_iff_ae_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (P Q : ProbabilityTheory.Kernel 𝒳 ℝ)
    [ProbabilityTheory.IsMarkovKernel P] [ProbabilityTheory.IsMarkovKernel Q]
    (hP : ∀ x, P x circleDomainᶜ = 0) (hQ : ∀ x, Q x circleDomainᶜ = 0)
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) {μ : Measure (𝒳 × ℝ)} (hμ : μ = μX ⊗ₘ Q) :
    popGCESRisk P β μ = popGCESRisk Q β μ ↔ ∀ᵐ x ∂μX, P x = Q x := by
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · let Δ : 𝒳 → ℝ := fun x ↦
      expectedGenCircEnergyScore circularChordalDist β (P x) (Q x) -
        expectedGenCircEnergyScore circularChordalDist β (Q x) (Q x)
    have hint_P : Integrable
        (fun x ↦ expectedGenCircEnergyScore circularChordalDist β (P x) (Q x)) μX := by
      simpa [expectedGenCircEnergyScore_def] using
        (integrable_genCircEnergyScore_compProd μX P Q hβ0.le).integral_compProd
    have hint_Q : Integrable
        (fun x ↦ expectedGenCircEnergyScore circularChordalDist β (Q x) (Q x)) μX := by
      simpa [expectedGenCircEnergyScore_def] using
        (integrable_genCircEnergyScore_compProd μX Q Q hβ0.le).integral_compProd
    have hae_zero : Δ =ᵐ[μX] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μX fun x ↦
          sub_nonneg.mpr (genCircEnergyScore_circularChordalDist_proper (P x) (Q x) hβ0 hβ2))
        (hint_P.sub hint_Q)).mp
        (by rw [← popGCESRisk_sub_self_eq μX P Q hβ0.le hμ, heq, sub_self])
    filter_upwards [hae_zero] with x hx
    exact (genCircEnergyScore_circularChordalDist_strictlyProper (hP x) (hQ x) hβ0 hβ2).mp
      (sub_eq_zero.mp hx)
  · rw [popGCESRisk_eq_integral μX P Q hβ0.le hμ, popGCESRisk_eq_integral μX Q Q hβ0.le hμ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

end PaperLib.Statistics
