module

public import PaperLib.Probability.Diffusion.UnadjustedLangevin.Convergence

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Concrete Gaussian Witness and Step-Size Boundary Sharpness for ULA

This module provides the concrete quadratic-potential witness and step-size boundary
sharpness results accompanying Dalalyan and Karagulyan (2019) Proposition 2 on
`EuclideanSpace ℝ (Fin d)`:

1. `PaperLib.ProbabilityTheory.gibbsMeasure_half_norm_sq_eq_stdGaussian`: identifies the
   stationary Gibbs measure
   `MeasureTheory.gibbsMeasure volume 1 (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)` with
   `stdGaussian (EuclideanSpace ℝ (Fin d))` via characteristic functions.
2. An unnamed `example` instantiating the one-step $L^2$-Wasserstein bound at step size `h = 1`
   on a unit-mean shifted Gaussian initialization.
3. `PaperLib.ProbabilityTheory.not_contraction_ula_at_boundary`: proves that at the boundary step
   size `h = 2 / (L : ℝ) = 2`, the one-step ULA map strictly increases the $L^2$-Wasserstein
   distance to the stationary Gaussian law, refuting any contraction
   `W₂(Law(X_next), π) ≤ c * W₂(Law(X), π)` with `c ≤ 1`.

## Main results

* `PaperLib.ProbabilityTheory.gibbsMeasure_half_norm_sq_eq_stdGaussian`.
* `PaperLib.ProbabilityTheory.not_contraction_ula_at_boundary`.

## References

* A. S. Dalalyan, *Theoretical guarantees for approximate sampling from smooth and log-concave
  densities*, J. R. Stat. Soc. Ser. B 79 (2017), 651–676, DOI: 10.1111/rssb.12183.
* A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin
  algorithm*, Ann. Appl. Probab. 27 (2017), 1551–1587, DOI: 10.1214/16-AAP1238.
* A. S. Dalalyan and A. Karagulyan, *User-friendly guarantees for the Langevin Monte Carlo with
  inaccurate gradient*, Stochastic Process. Appl. 129 (2019), 5278–5311,
  DOI: 10.1016/j.spa.2019.02.016.
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set WithLp
open PaperLib.Optimization.FirstOrder
open scoped ENNReal Gradient InnerProductSpace NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

private lemma strongConvexOn_half_norm_sq (d : ℕ) :
    StrongConvexOn univ (1 : ℝ) (fun x : Euc(d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]; simpa using convexOn_const (0 : ℝ) convex_univ

private lemma gradient_half_norm_sq {d : ℕ} (x : Euc(d)) :
    gradient (fun z : Euc(d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq x)).gradient

private lemma hasFiniteMoment_map_gaussian_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Euc(d)} {p : ℝ≥0∞} (hZ : MemLp Z p P) :
    TauCeti.HasFiniteMoment p (P.map Z) := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  have hmap := (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mpr hmap

private lemma toReal_eLpNorm_two_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → Euc(d)} (hu : MemLp u 2 P) :
    (eLpNorm u 2 P).toReal = (∫ ω, ‖u ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two],
    ← ofReal_integral_eq_lintegral_ofReal hu.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma rpow_integral_norm_add_sq_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → Euc(d)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, ‖f ω + g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (∫ ω, ‖f ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) + (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  change (∫ ω, ‖(f + g) ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ _
  rw [← toReal_eLpNorm_two_gaussian (hf.add hg), ← toReal_eLpNorm_two_gaussian hf,
    ← toReal_eLpNorm_two_gaussian hg]
  exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩).ne
    (eLpNorm_add_le (by norm_num))).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne)

private lemma sq_integral_le_integral_sq_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Euc(d)} (hf : MemLp f 2 P) :
    ‖∫ ω, f ω ∂P‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, f ω ∂P‖ ≤ ∫ ω, ‖f ω‖ ∂P := norm_integral_le_integral_norm f
  have h2 : (∫ ω, ‖f ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ zero_le_one)
      (by simpa using hf.norm) (memLp_const (1 : ℝ))
    simp only [mul_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, Real.one_rpow] at hcs
    have hpow := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2
    simp only [Real.rpow_two] at hpow
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun a ↦ sq_nonneg ‖f a‖)] at hpow
    exact hpow
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Identification of the standard Gaussian measure on `EuclideanSpace ℝ (Fin d)` as the Gibbs
measure of the standard quadratic potential `x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2`. -/
theorem gibbsMeasure_half_norm_sq_eq_stdGaussian (d : ℕ) :
    MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1
      (fun x : Euc(d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = stdGaussian (Euc(d)) := by
  let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hU_sc := strongConvexOn_half_norm_sq d
  have _ : IsProbabilityMeasure (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
    isProbabilityMeasure_gibbsMeasure zero_lt_one hU_sc
  have _ : IsProbabilityMeasure (stdGaussian (Euc(d))) := inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hI_eq : ∀ η : Euc(d),
      (∫ x : Euc(d), Complex.exp ((⟪x, η⟫_ℝ : ℂ) * Complex.I) *
        ((Real.exp (-U x) : ℝ) : ℂ) ∂volume) =
      ((√(2 * Real.pi) : ℝ) : ℂ) ^ d * ∏ i : Fin d, charFun (gaussianReal 0 1) (η i) := by
    intro η
    have hmp :=
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm).integral_comp'
      (fun x : Euc(d) ↦
        Complex.exp ((⟪x, η⟫_ℝ : ℂ) * Complex.I) * ((Real.exp (-U x) : ℝ) : ℂ))
    change ∫ y : Fin d → ℝ,
        Complex.exp ((⟪WithLp.toLp 2 y, η⟫_ℝ : ℂ) * Complex.I) *
          ((Real.exp (-U (WithLp.toLp 2 y)) : ℝ) : ℂ) ∂volume =
      ∫ x : Euc(d), Complex.exp ((⟪x, η⟫_ℝ : ℂ) * Complex.I) *
        ((Real.exp (-U x) : ℝ) : ℂ) ∂volume at hmp
    rw [← hmp,
      show (fun y : Fin d → ℝ ↦
        Complex.exp ((⟪WithLp.toLp 2 y, η⟫_ℝ : ℂ) * Complex.I) *
          ((Real.exp (-U (WithLp.toLp 2 y)) : ℝ) : ℂ)) =
        fun y ↦ ∏ i : Fin d, (Complex.exp (((y i * η i : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(1 / 2 : ℝ) * (y i) ^ 2) : ℝ) : ℂ)) from funext fun y ↦ by
        have hinn : ⟪WithLp.toLp 2 y, η⟫_ℝ = ∑ i : Fin d, y i * η i := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        have hnorm : U (WithLp.toLp 2 y) = ∑ i : Fin d, (1 / 2 : ℝ) * (y i) ^ 2 := by
          simp [U, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        rw [hinn, hnorm, ← Finset.sum_neg_distrib, Real.exp_sum]
        push_cast; simp only [Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring_nf,
      integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (t : ℝ) ↦
        Complex.exp (((t * η i : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ))]
    have h1d : ∀ c : ℝ,
        (∫ t : ℝ, Complex.exp (((t * c : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ) ∂volume) =
        ((√(2 * Real.pi) : ℝ) : ℂ) * charFun (gaussianReal 0 1) c := fun c ↦ by
      rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero,
        show (fun t : ℝ ↦ gaussianPDFReal 0 1 t •
          Complex.exp ((c : ℂ) * (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ (√(2 * Real.pi))⁻¹ •
            (Complex.exp (((t * c : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ)) from funext fun t ↦ by
            rw [gaussianPDFReal_def]
            simp only [sub_zero, NNReal.coe_one, mul_one, Complex.real_smul, Complex.ofReal_mul,
              Complex.ofReal_inv]
            rw [show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring,
              show (c : ℂ) * (t : ℂ) = (t : ℂ) * (c : ℂ) from mul_comm _ _]
            ring,
        integral_smul, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),
        one_mul]
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZ_val : ((∫ x : Euc(d), Real.exp (-U x) ∂volume : ℝ) : ℂ) =
      ((√(2 * Real.pi) : ℝ) : ℂ) ^ d := by
    have h0 := hI_eq 0
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      PiLp.zero_apply, charFun_zero] at h0
    have h1 : (∫ x : Euc(d), ((Real.exp (-U x) : ℝ) : ℂ) ∂volume) =
        ((√(2 * Real.pi) : ℝ) : ℂ) ^ d := by simpa using h0
    rw [← integral_complex_ofReal]; exact h1
  have hlhs : charFun (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ξ =
      ∏ i : Fin d, charFun (gaussianReal 0 1) (ξ i) := by
    rw [charFun_apply, MeasureTheory.gibbsMeasure_def, integral_tilted]
    simp only [one_mul]
    have hnum : (∫ x : Euc(d), Real.exp (-U x) •
        Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ∂volume) =
        ((√(2 * Real.pi) : ℝ) : ℂ) ^ d *
          ∏ i : Fin d, charFun (gaussianReal 0 1) (ξ i) := by
      simpa [Complex.real_smul, mul_comm] using hI_eq ξ
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [integral_smul, hnum, Complex.real_smul, Complex.ofReal_inv, hZ_val, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (by positivity)).ne')), one_mul]
  have hrhs : charFun (stdGaussian (Euc(d))) ξ =
      ∏ i : Fin d, charFun (gaussianReal 0 1) (ξ i) := by
    have hm_char : AEStronglyMeasurable
        (fun x : Euc(d) ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))
        (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul_const
          Complex.I)).aestronglyMeasurable
    rw [← map_pi_eq_stdGaussian, charFun_apply,
      integral_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).aemeasurable hm_char]
    have hprod : (∫ y : Fin d → ℝ,
        Complex.exp ((⟪WithLp.toLp 2 y, ξ⟫_ℝ : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
        ∏ i : Fin d, charFun (gaussianReal 0 1) (ξ i) := by
      rw [show (fun y : Fin d → ℝ ↦ Complex.exp ((⟪WithLp.toLp 2 y, ξ⟫_ℝ : ℂ) * Complex.I)) =
          fun y ↦ ∏ i : Fin d, Complex.exp (((ξ i * y i : ℝ) : ℂ) * Complex.I) from
          funext fun y ↦ by
            have hinn : ⟪WithLp.toLp 2 y, ξ⟫_ℝ = ∑ i : Fin d, ξ i * y i := by
              rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
            rw [hinn]; push_cast; simp only [Finset.sum_mul, Complex.exp_sum]]
      have hpf : (∫ x : Fin d → ℝ,
          ∏ i : Fin d, Complex.exp (((ξ i * x i : ℝ) : ℂ) * Complex.I)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
          ∏ i : Fin d, ∫ t : ℝ, Complex.exp (((ξ i * t : ℝ) : ℂ) * Complex.I)
            ∂(gaussianReal 0 1) :=
        integral_fintype_prod_eq_prod
          (fun (i : Fin d) (t : ℝ) ↦ Complex.exp (((ξ i * t : ℝ) : ℂ) * Complex.I))
      simp only [charFun_apply_real, Complex.ofReal_mul] at hpf ⊢; exact hpf
    simpa using hprod
  exact hlhs.trans hrhs.symm

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : Euc(d), ‖z‖ ^ 2 ∂(stdGaussian (Euc(d))) = d := by
  obtain ⟨Ω_W, mΩ_W, P_W, W, hW⟩ := exists_isStandardBrownianVec d
  let _ := mΩ_W; have _ := hW.isProbabilityMeasure
  have hlaw : HasLaw (fun ω ↦ W 1 ω - W 0 ω) (stdGaussian (Euc(d))) P_W := by
    simpa using hW.hasLaw_sub_smul_stdGaussian le_rfl zero_le_one
  have hint := integral_map (μ := P_W)
    ((hW.measurable_eval 1).sub (hW.measurable_eval 0)).aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ y : Euc(d), ‖y‖ ^ 2 ∂(Measure.map (fun ω ↦ W 1 ω - W 0 ω) P_W) =
    ∫ ω : Ω_W, ‖W 1 ω - W 0 ω‖ ^ 2 ∂P_W at hint
  rw [hlaw.map_eq] at hint; rw [hint]
  rw [show (fun ω ↦ ‖W 1 ω - W 0 ω‖ ^ 2) =
      fun ω ↦ ‖Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (W 1 ω - W 0 ω)‖ ^ 2 from
      funext fun ω ↦ by simp,
    hW.integral_norm_toEuclideanLin_sub_sq 1 le_rfl zero_le_one]
  simp only [Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin, sub_zero, mul_one]

private lemma memLp_id_stdGaussian (d : ℕ) :
    MemLp (fun z : Euc(d) ↦ z) 2 (stdGaussian (Euc(d))) :=
  TauCeti.memLp_of_hasFiniteMoment_map aemeasurable_id
    (Measure.map_id ▸ (gibbsMeasure_half_norm_sq_eq_stdGaussian d ▸
      hasFiniteMoment_gibbsMeasure zero_lt_one (strongConvexOn_half_norm_sq d) 2))

private lemma integral_norm_sq_add_smul_aux {d : ℕ} (γ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure γ₀] (hmean : ∫ x : Euc(d), x ∂γ₀ = 0)
    (hz_mem : MemLp (fun z : Euc(d) ↦ z) 2 γ₀)
    (hsq : ∫ z : Euc(d), ‖z‖ ^ 2 ∂γ₀ = d) (a b : ℝ) :
    ∫ p : Euc(d) × Euc(d), ‖a • p.1 + b • p.2‖ ^ 2 ∂(γ₀.prod γ₀) =
      (a ^ 2 + b ^ 2) * (d : ℝ) := by
  have hp1 : MemLp (fun p : Euc(d) × Euc(d) ↦ p.1) 2 (γ₀.prod γ₀) :=
    hz_mem.comp_measurePreserving ⟨measurable_fst, Measure.fst_prod⟩
  have hp2 : MemLp (fun p : Euc(d) × Euc(d) ↦ p.2) 2 (γ₀.prod γ₀) :=
    hz_mem.comp_measurePreserving ⟨measurable_snd, Measure.snd_prod⟩
  have hint_in : Integrable (fun p : Euc(d) × Euc(d) ↦ 2 * ⟪a • p.1, b • p.2⟫_ℝ) (γ₀.prod γ₀) :=
    (((hp1.const_smul a).norm.integrable_mul (hp2.const_smul b).norm).mono'
      ((hp1.const_smul a).aestronglyMeasurable.inner (hp2.const_smul b).aestronglyMeasurable)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).const_mul
      2
  have hint12 : Integrable (fun p : Euc(d) × Euc(d) ↦ ⟪a • p.1, b • p.2⟫_ℝ) (γ₀.prod γ₀) := by
    simpa [div_eq_inv_mul] using hint_in.const_mul (2 : ℝ)⁻¹
  have hin0 : ∫ p : Euc(d) × Euc(d), ⟪a • p.1, b • p.2⟫_ℝ ∂(γ₀.prod γ₀) = 0 := by
    rw [MeasureTheory.integral_prod (fun p : Euc(d) × Euc(d) ↦ ⟪a • p.1, b • p.2⟫_ℝ) hint12]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    simp only [Pi.zero_apply]
    have hint_y : ∫ y : Euc(d), (innerSL ℝ x) y ∂γ₀ = 0 := by
      have hcomm := (innerSL ℝ x).integral_comp_comm (hz_mem.integrable one_le_two)
      change (∫ y : Euc(d), (innerSL ℝ x) y ∂γ₀) = (innerSL ℝ x) (∫ y, y ∂γ₀) at hcomm
      rw [hcomm, hmean, map_zero]
    rw [show (fun y : Euc(d) ↦ ⟪a • x, b • y⟫_ℝ) = fun y ↦ (a * b) * (innerSL ℝ x) y from
        funext fun y ↦ by
          simp only [inner_smul_left, inner_smul_right, conj_trivial, innerSL_apply_apply]; ring,
      integral_const_mul, hint_y, mul_zero]
  have h1_sq : ∫ p : Euc(d) × Euc(d), ‖p.1‖ ^ 2 ∂(γ₀.prod γ₀) = (d : ℝ) := by
    have hm1 : ∫ x : Euc(d), ‖x‖ ^ 2 ∂(Measure.map Prod.fst (γ₀.prod γ₀)) =
        ∫ p : Euc(d) × Euc(d), ‖p.1‖ ^ 2 ∂(γ₀.prod γ₀) :=
      integral_map measurable_fst.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
    change ∫ x : Euc(d), ‖x‖ ^ 2 ∂((γ₀.prod γ₀).fst) = _ at hm1
    rw [Measure.fst_prod] at hm1
    exact hm1.symm.trans hsq
  have h2_sq : ∫ p : Euc(d) × Euc(d), ‖p.2‖ ^ 2 ∂(γ₀.prod γ₀) = (d : ℝ) := by
    have hm2 : ∫ x : Euc(d), ‖x‖ ^ 2 ∂(Measure.map Prod.snd (γ₀.prod γ₀)) =
        ∫ p : Euc(d) × Euc(d), ‖p.2‖ ^ 2 ∂(γ₀.prod γ₀) :=
      integral_map measurable_snd.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
    change ∫ x : Euc(d), ‖x‖ ^ 2 ∂((γ₀.prod γ₀).snd) = _ at hm2
    rw [Measure.snd_prod] at hm2
    exact hm2.symm.trans hsq
  have hadd_sq : ∀ p : Euc(d) × Euc(d), ‖a • p.1 + b • p.2‖ ^ 2 =
      (a ^ 2 * ‖p.1‖ ^ 2 + 2 * ⟪a • p.1, b • p.2⟫_ℝ) + b ^ 2 * ‖p.2‖ ^ 2 := fun p ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs]
  simp_rw [hadd_sq]
  rw [integral_add (f := fun p : Euc(d) × Euc(d) ↦ a ^ 2 * ‖p.1‖ ^ 2 + 2 * ⟪a • p.1, b • p.2⟫_ℝ)
      (g := fun p : Euc(d) × Euc(d) ↦ b ^ 2 * ‖p.2‖ ^ 2)
      ((hp1.norm.integrable_sq.const_mul (a ^ 2)).add hint_in)
      (hp2.norm.integrable_sq.const_mul (b ^ 2)),
    integral_add (f := fun p : Euc(d) × Euc(d) ↦ a ^ 2 * ‖p.1‖ ^ 2)
      (g := fun p : Euc(d) × Euc(d) ↦ 2 * ⟪a • p.1, b • p.2⟫_ℝ)
      (hp1.norm.integrable_sq.const_mul (a ^ 2)) hint_in]
  simp_rw [integral_const_mul]
  rw [hin0, mul_zero, add_zero, h1_sq, h2_sq]; ring

private lemma integral_norm_sq_add_smul_stdGaussian {d : ℕ} (a b : ℝ) :
    ∫ p : Euc(d) × Euc(d), ‖a • p.1 + b • p.2‖ ^ 2 ∂
      ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))) = (a ^ 2 + b ^ 2) * (d : ℝ) :=
  integral_norm_sq_add_smul_aux (stdGaussian (Euc(d))) integral_id_stdGaussian
    (memLp_id_stdGaussian d) (integral_norm_sq_stdGaussian d) a b

private lemma le_wassersteinEDist_of_coupling_sq_ge {d : ℕ}
    {μ ν : Measure (Euc(d))} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ γ : Measure (Euc(d) × Euc(d)), TauCeti.IsCoupling γ μ ν →
      Integrable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) γ →
      δ ^ 2 ≤ ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ) :
    ENNReal.ofReal δ ≤ TauCeti.wassersteinEDist 2 μ ν := by
  refine TauCeti.le_wassersteinEDist fun γ hγ ↦ ?_
  rcases eq_or_ne (eLpNorm (fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) 2 γ) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · have hm : AEStronglyMeasurable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖) γ :=
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
    have heLp_eq : eLpNorm (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖) 2 γ =
        eLpNorm (fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) 2 γ := le_antisymm
      (eLpNorm_mono_eNorm hm fun z ↦ by simp [eDist_eq_eNorm_sub])
      (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ by
        simp [eDist_eq_eNorm_sub])
    have hmem : MemLp (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖) 2 γ :=
      memLp_iff.mpr (heLp_eq ▸ lt_top_iff_ne_top.mpr hne)
    have hsq_int : Integrable (fun z : Euc(d) × Euc(d) ↦ ‖z.1 - z.2‖ ^ 2) γ := by
      simpa using hmem.integrable_sq
    have h1 : eLpNorm (fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) 2 γ ^ (2 : ℕ) =
        ∫⁻ z : Euc(d) × Euc(d), edist z.1 z.2 ^ (2 : ℕ) ∂γ := by
      have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable (μ := γ)
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hr
    have h2 : ENNReal.ofReal (δ ^ 2) ≤
        (eLpNorm (fun z : Euc(d) × Euc(d) ↦ edist z.1 z.2) 2 γ) ^ (2 : ℕ) := by
      rw [h1, TauCeti.lintegral_edist_sq_eq_ofReal_integral hsq_int]
      exact ENNReal.ofReal_le_ofReal (hbound γ hγ hsq_int)
    rw [ENNReal.ofReal_pow hδ 2, ← ENNReal.rpow_two (ENNReal.ofReal δ), ← ENNReal.rpow_two,
      ENNReal.rpow_le_rpow_iff zero_lt_two] at h2
    exact h2

private lemma wassersteinEDist_stdGaussian_shift {d : ℕ} (m : Euc(d)) :
    (TauCeti.wassersteinEDist 2 ((stdGaussian (Euc(d))).map (fun z ↦ m + z))
      (stdGaussian (Euc(d)))).toReal = ‖m‖ := by
  let γ₀ : Measure (Euc(d)) := stdGaussian (Euc(d))
  have _ : IsProbabilityMeasure γ₀ := inferInstance
  have hupp : TauCeti.wassersteinEDist 2 (γ₀.map (fun z ↦ m + z)) γ₀ ≤ ENNReal.ofReal ‖m‖ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist
      (continuous_const_add m).aemeasurable 2).trans_eq ?_
    rw [show (fun x : Euc(d) ↦ edist x (m + x)) = fun _ ↦ ENNReal.ofReal ‖m‖ from
      funext fun x ↦ by rw [edist_dist, dist_eq_norm]; simp [norm_neg],
      eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero γ₀)]; simp
  have hlow : ENNReal.ofReal ‖m‖ ≤ TauCeti.wassersteinEDist 2 (γ₀.map (fun z ↦ m + z)) γ₀ := by
    refine le_wassersteinEDist_of_coupling_sq_ge (norm_nonneg m) fun γ_c hγ _ ↦ ?_
    have _ : IsProbabilityMeasure γ_c :=
      ⟨by rw [← Measure.snd_univ, hγ.snd_eq]; exact measure_univ⟩
    have hz_mem := memLp_id_stdGaussian d
    have hm1 : MemLp (fun x : Euc(d) ↦ x) 2 (γ₀.map fun z ↦ m + z) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        (continuous_const_add m).aemeasurable).mpr ((memLp_const m).add hz_mem)
    have hmem1 := hm1.comp_measurePreserving hγ.measurePreserving_fst
    have hmem2 := hz_mem.comp_measurePreserving hγ.measurePreserving_snd
    have h1 : ∫ z : Euc(d) × Euc(d), z.1 ∂γ_c = m := by
      have hm := integral_map measurable_fst.aemeasurable
        (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : Euc(d) ↦ x) γ_c.fst)
      dsimp only [id_eq] at hm
      have hm2 := integral_map (continuous_const_add m).aemeasurable
        (aestronglyMeasurable_id (μ := γ₀.map fun z ↦ m + z))
      dsimp only [id_eq] at hm2
      rw [← Measure.fst, hγ.fst_eq, hm2,
        integral_add (integrable_const m) (hz_mem.integrable one_le_two),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_id_stdGaussian, add_zero] at hm
      exact hm.symm
    have h2 : ∫ z : Euc(d) × Euc(d), z.2 ∂γ_c = 0 := by
      have hm := integral_map measurable_snd.aemeasurable
        (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : Euc(d) ↦ x) γ_c.snd)
      dsimp only [id_eq] at hm
      rw [← Measure.snd, hγ.snd_eq, integral_id_stdGaussian] at hm
      exact hm.symm
    have hmean : ∫ z : Euc(d) × Euc(d), (z.1 - z.2) ∂γ_c = m := by
      change ∫ z : Euc(d) × Euc(d),
        ((fun x : Euc(d) ↦ x) ∘ Prod.fst) z - ((fun z : Euc(d) ↦ z) ∘ Prod.snd) z ∂γ_c = m
      rw [integral_sub (hmem1.integrable one_le_two) (hmem2.integrable one_le_two)]
      dsimp only [Function.comp_apply]
      rw [h1, h2, sub_zero]
    exact hmean ▸ sq_integral_le_integral_sq_gaussian (hmem1.sub hmem2)
  exact (congrArg ENNReal.toReal (le_antisymm hupp hlow)).trans
    (ENNReal.toReal_ofReal (norm_nonneg m))

private lemma gaussian_shift_init_dist {d : ℕ} (hd : 0 < d) :
    let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let m : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let P : Measure (Euc(d) × Euc(d)) := (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))
    let X : Euc(d) × Euc(d) → Euc(d) := fun p ↦ m + p.1
    let R : Euc(d) × Euc(d) → Euc(d) := fun p ↦ p.2
    MemLp X 2 P ∧ HasLaw R (stdGaussian (Euc(d))) P ∧ IndepFun R X P ∧
      (TauCeti.wassersteinEDist 2 (Measure.map X P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal = 1 := by
  let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hgibbs := gibbsMeasure_half_norm_sq_eq_stdGaussian d
  let m : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let P : Measure (Euc(d) × Euc(d)) := (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))
  have _ : IsProbabilityMeasure P := inferInstance
  let X : Euc(d) × Euc(d) → Euc(d) := fun p ↦ m + p.1
  let R : Euc(d) × Euc(d) → Euc(d) := fun p ↦ p.2
  have hR : HasLaw R (stdGaussian (Euc(d))) P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hindep : IndepFun R X P := (indepFun_prod (measurable_const_add m) measurable_id).symm
  have hX_mem : MemLp X 2 P :=
    (memLp_const m).add ((memLp_id_stdGaussian d).comp_measurePreserving
      ⟨measurable_fst, Measure.fst_prod⟩)
  have hW_init : (TauCeti.wassersteinEDist 2 (Measure.map X P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal = 1 := by
    have hmapX : Measure.map X P = (stdGaussian (Euc(d))).map (fun z ↦ m + z) := by
      change P.map ((fun z ↦ m + z) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_const_add m) measurable_fst, ← Measure.fst,
        Measure.fst_prod]
    rw [hgibbs, hmapX, wassersteinEDist_stdGaussian_shift m]; simp [m]
  exact ⟨hX_mem, hR, hindep, hW_init⟩

/- **Concrete Gaussian ULA witness**: for any positive dimension `d > 0`, the standard quadratic
potential `U x = (1 / 2 : ℝ) * ‖x‖ ^ 2` (`μ = 1`, `L = 1`) has stationary law
`stdGaussian (Euc(d))`, and starting from a unit-mean shifted Gaussian `X = m + Z`
(`W₂(Law(X), gibbsMeasure volume 1 U) = 1`), one ULA step at `h = 1` satisfies
`W₂(Law(X_next), gibbsMeasure volume 1 U) ≤ 1.65 * (d : ℝ) ^ (1 / 2 : ℝ)`. -/
example {d : ℕ} (hd : 0 < d) :
    let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    Differentiable ℝ U ∧ StrongConvexOn univ (1 : ℝ) U ∧ LipschitzWith 1 (gradient U) ∧
    MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U = stdGaussian (Euc(d)) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X R : Ω → Euc(d)),
      MemLp X 2 P ∧ HasLaw R (stdGaussian (Euc(d))) P ∧ IndepFun R X P ∧
      (TauCeti.wassersteinEDist 2 (Measure.map X P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal = 1 ∧
      (TauCeti.wassersteinEDist 2
        (Measure.map (fun ω ↦ X ω - (1 : ℝ) • gradient U (X ω) + √(2 * 1) • R ω) P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ≤
        1.65 * (d : ℝ) ^ (1 / 2 : ℝ) := by
  let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hU_diff : Differentiable ℝ U := fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt
  have hU_sc := strongConvexOn_half_norm_sq d
  have hU_lip : LipschitzWith 1 (gradient U) := by
    rw [show gradient U = id from funext gradient_half_norm_sq]; exact LipschitzWith.id
  obtain ⟨hX_mem, hR, hindep, hW_init⟩ := gaussian_shift_init_dist hd
  have hW_next := wassersteinEDist_ula_le zero_lt_one hU_diff hU_sc hU_lip (by norm_num)
    zero_lt_one (by norm_num) hX_mem hR hindep
  simp only [NNReal.coe_one, sub_self, max_self, zero_mul, zero_add, one_pow,
    one_mul] at hW_next
  have hsqrt2 : √(2 * (1 : ℝ)) = √2 := by norm_num
  rw [hsqrt2, mul_one] at hW_next
  rw [show (2 : ℝ) * 1 = 2 from mul_one 2]
  refine ⟨hU_diff, hU_sc, hU_lip, gibbsMeasure_half_norm_sq_eq_stdGaussian d,
    Euc(d) × Euc(d), inferInstance, (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d))),
    inferInstance, _, _, hX_mem, hR, hindep, hW_init, ?_⟩
  simpa only [U] using hW_next

private noncomputable def boundaryMap {d : ℕ} (m : Euc(d)) (p : Euc(d) × Euc(d)) : Euc(d) :=
  -m + ((-1 : ℝ) • p.1 + (2 : ℝ) • p.2)

private lemma integral_boundary_map_aux {d : ℕ} (m : Euc(d))
    (γ₀ : Measure (Euc(d))) [IsProbabilityMeasure γ₀]
    (hmean : ∫ x : Euc(d), x ∂γ₀ = 0)
    (hz_mem : MemLp (fun z : Euc(d) ↦ z) 2 γ₀) :
    MemLp (boundaryMap m) 2 (γ₀.prod γ₀) ∧
      ∫ x : Euc(d), x ∂(Measure.map (boundaryMap m) (γ₀.prod γ₀)) = -m := by
  have hp1_mem : MemLp (fun p : Euc(d) × Euc(d) ↦ p.1) 2 (γ₀.prod γ₀) :=
    hz_mem.comp_measurePreserving ⟨measurable_fst, Measure.fst_prod⟩
  have hp2_mem : MemLp (fun p : Euc(d) × Euc(d) ↦ p.2) 2 (γ₀.prod γ₀) :=
    hz_mem.comp_measurePreserving ⟨measurable_snd, Measure.snd_prod⟩
  have hs1 : MemLp (fun p : Euc(d) × Euc(d) ↦ (-1 : ℝ) • p.1) 2 (γ₀.prod γ₀) :=
    hp1_mem.const_smul (-1 : ℝ)
  have hs2 : MemLp (fun p : Euc(d) × Euc(d) ↦ (2 : ℝ) • p.2) 2 (γ₀.prod γ₀) :=
    hp2_mem.const_smul (2 : ℝ)
  have hf_mem : MemLp (boundaryMap m) 2 (γ₀.prod γ₀) :=
    (memLp_const (-m)).add (hs1.add hs2)
  refine ⟨hf_mem, ?_⟩
  have him := integral_map hf_mem.aestronglyMeasurable.aemeasurable
    (aestronglyMeasurable_id (μ := Measure.map (boundaryMap m) (γ₀.prod γ₀)))
  dsimp only [id_eq] at him
  have hp1_int : ∫ p : Euc(d) × Euc(d), p.1 ∂(γ₀.prod γ₀) = 0 := by
    have hm := integral_map measurable_fst.aemeasurable
      (continuous_id.aestronglyMeasurable :
        AEStronglyMeasurable (fun x : Euc(d) ↦ x) (γ₀.prod γ₀).fst)
    dsimp only [id_eq] at hm
    rw [← Measure.fst, Measure.fst_prod, hmean] at hm
    exact hm.symm
  have hp2_int : ∫ p : Euc(d) × Euc(d), p.2 ∂(γ₀.prod γ₀) = 0 := by
    have hm := integral_map measurable_snd.aemeasurable
      (continuous_id.aestronglyMeasurable :
        AEStronglyMeasurable (fun x : Euc(d) ↦ x) (γ₀.prod γ₀).snd)
    dsimp only [id_eq] at hm
    rw [← Measure.snd, Measure.snd_prod, hmean] at hm
    exact hm.symm
  have hmap_eq : (fun p : Euc(d) × Euc(d) ↦ boundaryMap m p) =
      fun p ↦ -m + ((-1 : ℝ) • p.1 + (2 : ℝ) • p.2) := rfl
  rw [him, hmap_eq,
    integral_add (f := fun _ : Euc(d) × Euc(d) ↦ -m)
      (g := fun p : Euc(d) × Euc(d) ↦ (-1 : ℝ) • p.1 + (2 : ℝ) • p.2)
      (integrable_const (-m))
      ((hs1.integrable one_le_two).add (hs2.integrable one_le_two)),
    integral_add (f := fun p : Euc(d) × Euc(d) ↦ (-1 : ℝ) • p.1)
      (g := fun p : Euc(d) × Euc(d) ↦ (2 : ℝ) • p.2)
      (hs1.integrable one_le_two) (hs2.integrable one_le_two),
    integral_smul, integral_smul, hp1_int, hp2_int, smul_zero, smul_zero, add_zero, add_zero,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_boundary_map_eq_neg_m {d : ℕ} (m : Euc(d)) :
    MemLp (boundaryMap m) 2 ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))) ∧
      ∫ x : Euc(d), x ∂(Measure.map (boundaryMap m)
        ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d))))) = -m :=
  integral_boundary_map_aux m (stdGaussian (Euc(d))) integral_id_stdGaussian
    (memLp_id_stdGaussian d)

private lemma boundary_coupling_mean_zero {d : ℕ} (m : Euc(d))
    (γ_c : Measure (Euc(d) × Euc(d))) [IsProbabilityMeasure γ_c]
    (hγ : TauCeti.IsCoupling γ_c
      (Measure.map (boundaryMap m) ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))))
      (stdGaussian (Euc(d)))) :
    MemLp (fun z : Euc(d) × Euc(d) ↦ z.1) 2 γ_c ∧
      MemLp (fun z : Euc(d) × Euc(d) ↦ z.2) 2 γ_c ∧
      MemLp (boundaryMap m) 2 ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))) ∧
      ∫ z : Euc(d) × Euc(d), ((z.1 + m) - z.2) ∂γ_c = 0 := by
  obtain ⟨hf_mem, hf_int⟩ := integral_boundary_map_eq_neg_m m
  have hz_mem := memLp_id_stdGaussian d
  have hm1 : MemLp (fun x : Euc(d) ↦ x) 2
      (Measure.map (boundaryMap m) ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d))))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf_mem.aestronglyMeasurable.aemeasurable).mpr
      hf_mem
  have hmem1 := hm1.comp_measurePreserving hγ.measurePreserving_fst
  have hmem2 := hz_mem.comp_measurePreserving hγ.measurePreserving_snd
  have h1_int : ∫ z : Euc(d) × Euc(d), z.1 ∂γ_c = -m := by
    have hm := integral_map measurable_fst.aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : Euc(d) ↦ x) γ_c.fst)
    dsimp only [id_eq] at hm
    rw [← Measure.fst, hγ.fst_eq, hf_int] at hm
    exact hm.symm
  have h2_int : ∫ z : Euc(d) × Euc(d), z.2 ∂γ_c = 0 := by
    have hm := integral_map measurable_snd.aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : Euc(d) ↦ x) γ_c.snd)
    dsimp only [id_eq] at hm
    rw [← Measure.snd, hγ.snd_eq, integral_id_stdGaussian] at hm
    exact hm.symm
  have hW_mean : ∫ z : Euc(d) × Euc(d), ((z.1 + m) - z.2) ∂γ_c = 0 := by
    rw [show (fun z : Euc(d) × Euc(d) ↦ (z.1 + m) - z.2) =
        fun z ↦ (z.1 - z.2) + m from funext fun z ↦ by abel,
      integral_add (f := fun z : Euc(d) × Euc(d) ↦ z.1 - z.2) (g := fun _ ↦ m)
        ((hmem1.integrable one_le_two).sub (hmem2.integrable one_le_two))
        (integrable_const m),
      integral_sub (f := fun z : Euc(d) × Euc(d) ↦ z.1) (g := fun z ↦ z.2)
        (hmem1.integrable one_le_two) (hmem2.integrable one_le_two),
      h1_int, h2_int, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]; simp
  exact ⟨hmem1, hmem2, hf_mem, hW_mean⟩

private lemma boundary_coupling_pythagoras {d : ℕ} (m : Euc(d)) (hm : ‖m‖ = 1)
    (γ_c : Measure (Euc(d) × Euc(d))) [IsProbabilityMeasure γ_c]
    (hW_mem : MemLp (fun z : Euc(d) × Euc(d) ↦ (z.1 + m) - z.2) 2 γ_c)
    (hW_mean : ∫ z : Euc(d) × Euc(d), ((z.1 + m) - z.2) ∂γ_c = 0) :
    ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ_c =
      1 + ∫ z : Euc(d) × Euc(d), ‖(z.1 + m) - z.2‖ ^ 2 ∂γ_c := by
  let W_rv : Euc(d) × Euc(d) → Euc(d) := fun z ↦ (z.1 + m) - z.2
  have hc0 : ∫ z : Euc(d) × Euc(d), ⟪-m, W_rv z⟫_ℝ ∂γ_c = 0 := by
    have hcomm := (innerSL ℝ (-m)).integral_comp_comm (hW_mem.integrable one_le_two)
    change (∫ z : Euc(d) × Euc(d), ⟪-m, W_rv z⟫_ℝ ∂γ_c) =
      (innerSL ℝ (-m)) (∫ z : Euc(d) × Euc(d), W_rv z ∂γ_c) at hcomm
    rw [hcomm, hW_mean, map_zero]
  have hint_c : Integrable (fun z : Euc(d) × Euc(d) ↦ 2 * ⟪-m, W_rv z⟫_ℝ) γ_c :=
    ((innerSL ℝ (-m)).integrable_comp (hW_mem.integrable one_le_two)).const_mul 2
  have hsq_exp : ∀ z : Euc(d) × Euc(d),
      ‖z.1 - z.2‖ ^ 2 = (‖-m‖ ^ 2 + 2 * ⟪-m, W_rv z⟫_ℝ) + ‖W_rv z‖ ^ 2 := fun z ↦ by
    rw [show z.1 - z.2 = (-m) + W_rv z by simp [W_rv]; abel, norm_add_sq_real]
  simp_rw [hsq_exp]
  rw [integral_add (f := fun z : Euc(d) × Euc(d) ↦ ‖-m‖ ^ 2 + 2 * ⟪-m, W_rv z⟫_ℝ)
      (g := fun z ↦ ‖W_rv z‖ ^ 2)
      ((integrable_const (‖-m‖ ^ 2)).add hint_c) hW_mem.norm.integrable_sq,
    integral_add (f := fun _ : Euc(d) × Euc(d) ↦ ‖-m‖ ^ 2)
      (g := fun z ↦ 2 * ⟪-m, W_rv z⟫_ℝ) (integrable_const (‖-m‖ ^ 2)) hint_c,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    norm_neg, hm, one_pow, integral_const_mul, hc0, mul_zero, add_zero]

private lemma not_contraction_ula_at_boundary_coupling_lb {d : ℕ} (hd : 0 < d) (m : Euc(d))
    (hm : ‖m‖ = 1) (γ_c : Measure (Euc(d) × Euc(d)))
    (hγ : TauCeti.IsCoupling γ_c
      (Measure.map (boundaryMap m) ((stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))))
      (stdGaussian (Euc(d)))) :
    1 + (√5 - 1) ^ 2 * (d : ℝ) ≤ ∫ z : Euc(d) × Euc(d), ‖z.1 - z.2‖ ^ 2 ∂γ_c := by
  have _ : IsProbabilityMeasure γ_c :=
    ⟨by rw [← Measure.snd_univ, hγ.snd_eq]; exact measure_univ⟩
  obtain ⟨hmem1, hmem2, hf_mem, hW_mean⟩ := boundary_coupling_mean_zero m γ_c hγ
  let W_rv : Euc(d) × Euc(d) → Euc(d) := fun z ↦ (z.1 + m) - z.2
  have hW_mem : MemLp W_rv 2 γ_c := (hmem1.add (memLp_const m)).sub hmem2
  have hdecomp := boundary_coupling_pythagoras m hm γ_c hW_mem hW_mean
  have h5 : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm_sq_a : AEStronglyMeasurable (fun x : Euc(d) ↦ ‖x + m‖ ^ 2) (γ_c.map Prod.fst) :=
    ((continuous_id.add continuous_const).norm.pow 2).aestronglyMeasurable
  have h1_sq : ∫ z : Euc(d) × Euc(d), ‖z.1 + m‖ ^ 2 ∂γ_c = 5 * (d : ℝ) := by
    have hi1 : ∫ z : Euc(d) × Euc(d), ‖z.1 + m‖ ^ 2 ∂γ_c =
        ∫ x : Euc(d), ‖x + m‖ ^ 2 ∂(γ_c.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable hm_sq_a).symm
    rw [hi1, ← Measure.fst, hγ.fst_eq, integral_map hf_mem.aestronglyMeasurable.aemeasurable
      (hγ.fst_eq ▸ hm_sq_a)]
    have hsimp : (fun p : Euc(d) × Euc(d) ↦ ‖boundaryMap m p + m‖ ^ 2) =
        fun p ↦ ‖(-1 : ℝ) • p.1 + (2 : ℝ) • p.2‖ ^ 2 := funext fun p ↦ by
      simp only [boundaryMap, neg_add_cancel_comm]
    rw [hsimp, integral_norm_sq_add_smul_stdGaussian (-1) 2]; ring
  have hm_sq_b : AEStronglyMeasurable (fun x : Euc(d) ↦ ‖x‖ ^ 2) (γ_c.map Prod.snd) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have h2_sq : ∫ z : Euc(d) × Euc(d), ‖z.2‖ ^ 2 ∂γ_c = (d : ℝ) := by
    have hi2 : ∫ z : Euc(d) × Euc(d), ‖z.2‖ ^ 2 ∂γ_c =
        ∫ x : Euc(d), ‖x‖ ^ 2 ∂(γ_c.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable hm_sq_b).symm
    rw [hi2, ← Measure.snd, hγ.snd_eq, integral_norm_sq_stdGaussian d]
  have htri := rpow_integral_norm_add_sq_gaussian hW_mem hmem2
  have hadd_w : ∀ z : Euc(d) × Euc(d), W_rv z + z.2 = z.1 + m := fun z ↦ by simp [W_rv]
  simp_rw [hadd_w] at htri
  rw [h1_sq, h2_sq, ← Real.sqrt_eq_rpow (5 * (d : ℝ)),
    ← Real.sqrt_eq_rpow (d : ℝ), Real.sqrt_mul (by norm_num)] at htri
  have hle_sqrt : (√5 - 1) * √(d : ℝ) ≤
      (∫ z : Euc(d) × Euc(d), ‖W_rv z‖ ^ 2 ∂γ_c) ^ (1 / 2 : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h5.le) (Real.sqrt_nonneg _)) hle_sqrt 2
  rw [mul_pow, Real.sq_sqrt hd_pos.le, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
  linarith [hdecomp, hpow]

private lemma not_contraction_ula_at_boundary_aux {d : ℕ} (hd : 0 < d) :
    let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let m : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let P : Measure (Euc(d) × Euc(d)) := (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))
    let X : Euc(d) × Euc(d) → Euc(d) := fun p ↦ m + p.1
    let R : Euc(d) × Euc(d) → Euc(d) := fun p ↦ p.2
    1 < (TauCeti.wassersteinEDist 2
      (Measure.map (fun ω ↦ X ω - (2 : ℝ) • gradient U (X ω) + √(2 * 2) • R ω) P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal := by
  let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hU_sc := strongConvexOn_half_norm_sq d
  have hgrad : gradient U = id := funext gradient_half_norm_sq
  have hgibbs := gibbsMeasure_half_norm_sq_eq_stdGaussian d
  let m : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hm_norm : ‖m‖ = 1 := by simp [m]
  let P : Measure (Euc(d) × Euc(d)) := (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))
  have _ : IsProbabilityMeasure P := inferInstance
  let X : Euc(d) × Euc(d) → Euc(d) := fun p ↦ m + p.1
  let R : Euc(d) × Euc(d) → Euc(d) := fun p ↦ p.2
  let X_next : Euc(d) × Euc(d) → Euc(d) :=
    fun p ↦ X p - (2 : ℝ) • gradient U (X p) + √(2 * 2) • R p
  have h4 : √(2 * 2 : ℝ) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hX_next_eq : X_next = boundaryMap m := by
    ext p; simp only [X_next, X, R, hgrad, id, h4, two_smul, neg_one_smul, boundaryMap]; abel_nf
  have hX_next_mem : MemLp X_next 2 P := by
    rw [hX_next_eq]; exact (integral_boundary_map_eq_neg_m m).1
  let δ : ℝ := √(1 + (√5 - 1) ^ 2 * (d : ℝ))
  have h5 : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul_pos : 0 < (√5 - 1) ^ 2 * (d : ℝ) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr h5)) hd_pos
  have hδ_pos : 0 < 1 + (√5 - 1) ^ 2 * (d : ℝ) := add_pos zero_lt_one hmul_pos
  have hδ_gt : 1 < δ := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlow : ENNReal.ofReal δ ≤
      TauCeti.wassersteinEDist 2 (Measure.map X_next P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    rw [hgibbs, hX_next_eq]
    refine le_wassersteinEDist_of_coupling_sq_ge (Real.sqrt_nonneg _) fun γ_c hγ _ ↦ ?_
    rw [Real.sq_sqrt hδ_pos.le]
    exact not_contraction_ula_at_boundary_coupling_lb hd m hm_norm γ_c hγ
  have hW_next_ne_top :
      TauCeti.wassersteinEDist 2 (Measure.map X_next P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ≠ ⊤ := by
    have _ : IsProbabilityMeasure (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      isProbabilityMeasure_gibbsMeasure zero_lt_one hU_sc
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (hasFiniteMoment_gibbsMeasure zero_lt_one hU_sc 2)).mp
      (hasFiniteMoment_map_gaussian_memLp hX_next_mem)
  have hto := ENNReal.toReal_mono hW_next_ne_top hlow
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto
  exact hδ_gt.trans_le hto

/-- **Step-size boundary sharpness (`h = 2 / L`)**: for any positive dimension `d > 0`, on the
standard quadratic potential `U x = (1 / 2 : ℝ) * ‖x‖ ^ 2` (`μ = 1`, `L = 1`), at the boundary step
size `h = 2 / (L : ℝ) = 2`, ULA strictly expands the `W₂` distance from a shifted Gaussian
initial law `X = m + Z`
(`W₂(Law(X), gibbsMeasure volume 1 U) = 1 < W₂(Law(X_next), gibbsMeasure volume 1 U)`), so no
contraction `W₂(Law(X_next), gibbsMeasure volume 1 U) ≤ c * W₂(Law(X), gibbsMeasure volume 1 U)`
holds for any `c ≤ 1`. -/
theorem not_contraction_ula_at_boundary {d : ℕ} (hd : 0 < d) :
    ∃ (U : Euc(d) → ℝ) (μ : ℝ) (L : ℝ≥0) (h : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X R : Ω → Euc(d)),
      0 < μ ∧ Differentiable ℝ U ∧ StrongConvexOn univ μ U ∧ LipschitzWith L (gradient U) ∧
      μ ≤ L ∧ h = 2 / (L : ℝ) ∧
      MemLp X 2 P ∧ HasLaw R (stdGaussian (Euc(d))) P ∧ IndepFun R X P ∧
      0 < (TauCeti.wassersteinEDist 2 (Measure.map X P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ∧
      (TauCeti.wassersteinEDist 2 (Measure.map X P)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal <
        (TauCeti.wassersteinEDist 2
          (Measure.map (fun ω ↦ X ω - h • gradient U (X ω) + √(2 * h) • R ω) P)
          (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ∧
      ∀ c : ℝ, c ≤ 1 →
        ¬ ((TauCeti.wassersteinEDist 2
          (Measure.map (fun ω ↦ X ω - h • gradient U (X ω) + √(2 * h) • R ω) P)
          (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal ≤
          c * (TauCeti.wassersteinEDist 2 (Measure.map X P)
            (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal) := by
  let U : Euc(d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hU_diff : Differentiable ℝ U := fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt
  have hU_sc := strongConvexOn_half_norm_sq d
  have hU_lip : LipschitzWith 1 (gradient U) := by
    rw [show gradient U = id from funext gradient_half_norm_sq]; exact LipschitzWith.id
  let m : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let Ω := Euc(d) × Euc(d); let P : Measure Ω := (stdGaussian (Euc(d))).prod (stdGaussian (Euc(d)))
  have _ : IsProbabilityMeasure P := inferInstance
  let X : Ω → Euc(d) := fun p ↦ m + p.1; let R : Ω → Euc(d) := fun p ↦ p.2
  obtain ⟨hX_mem, hR, hindep, hW_init⟩ := gaussian_shift_init_dist hd
  have hW_gt : 1 < (TauCeti.wassersteinEDist 2
      (Measure.map (fun ω ↦ X ω - (2 : ℝ) • gradient U (X ω) + √(2 * 2) • R ω) P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal :=
    not_contraction_ula_at_boundary_aux hd
  have h1 : (TauCeti.wassersteinEDist 2 (Measure.map X P)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)).toReal = 1 :=
    hW_init
  refine ⟨U, 1, 1, 2, Ω, inferInstance, P, inferInstance, X, R, zero_lt_one, hU_diff, hU_sc,
    hU_lip, by norm_num, by norm_num, hX_mem, hR, hindep, ?_, ?_, fun c hc hle ↦ ?_⟩
  · simpa only [h1] using zero_lt_one
  · simpa only [h1] using hW_gt
  · rw [h1, mul_one] at hle; linarith

end PaperLib.ProbabilityTheory
