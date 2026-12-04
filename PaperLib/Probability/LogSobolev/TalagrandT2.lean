module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.MeasureTheory.OptimalTransport.LipschitzDuality
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bobkov–Ledoux Prékopa–Leindler Proof of Talagrand's $T_2$ Inequality

This module develops Talagrand's quadratic transportation–entropy inequality $T_2$ for strongly
log-concave probability measures on finite-dimensional real inner product spaces via the
Bobkov–Ledoux Prékopa–Leindler argument, together with quadratic finite-moment inheritance under
finite relative entropy, mean-shift bounds in $W_2$ and Kullback–Leibler divergence, and explicit
specializations to standard Gaussians, univariate Gaussians, and Lipschitz pushforwards of Gaussian
laws.

## Main declarations

* `MeasureTheory.hasFiniteMoment_two_of_klDiv_ne_top_of_integrable_exp_sq`: finite relative
  entropy against a probability measure with an integrable quadratic exponential guarantees a finite
  second moment.
* `StrongConvexOn.hasQuadraticTransportEntropy_of_withDensity`,
  `StrongConvexOn.wassersteinEDist_two_sq_le_of_withDensity`,
  `StrongConvexOn.hasQuadraticTransportEntropy_logConcave`,
  `StrongConvexOn.wassersteinEDist_two_sq_le_logConcaveMeasure`:
  direct Bobkov–Ledoux Prékopa–Leindler $T_2(\lambda^{-1})$ inequality for $\lambda$-strongly
  log-concave probability measures ($\lambda > 0$, using Mathlib's `StrongConvexOn Set.univ lam V`,
  independent of `OttoVillaniExt`).
* `MeasureTheory.norm_integral_sub_sq_le_wassersteinEDist_two_sq_toReal`,
  `StrongConvexOn.norm_integral_sub_sq_le_two_div_mul_klDiv_logConcave`:
  mean-difference squared-norm bounds from $W_2^2$ and from relative entropy.
* `ProbabilityTheory.stdGaussianPotential`,
  `ProbabilityTheory.strongConvexOn_stdGaussianPotential`,
  `ProbabilityTheory.stdGaussian_eq_logConcaveMeasure_stdGaussianPotential`,
  `ProbabilityTheory.hasQuadraticTransportEntropy_lipschitz_map_stdGaussian`,
  `ProbabilityTheory.wassersteinEDist_two_sq_le_lipschitz_map_stdGaussian`,
  `ProbabilityTheory.toReal_wassersteinEDist_two_sq_le_lipschitz_map_stdGaussian`,
  `ProbabilityTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_gaussianReal`,
  `ProbabilityTheory.norm_integral_sub_sq_le_two_mul_klDiv_stdGaussian`,
  `ProbabilityTheory.abs_integral_sub_sq_le_two_mul_klDiv_gaussianReal`: Gaussian and
  Lipschitz-Gaussian-image $T_2$ bounds and sharpness witnesses.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

section MomentInheritance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace MeasureTheory

/-- **Quadratic finite-moment inheritance from finite relative entropy**: if `klDiv μ ν ≠ ∞` and
some positive quadratic exponential `x ↦ exp (α * ‖x‖ ^ 2)` (`α > 0`) is integrable against `ν`,
then `μ` has finite second moment (`TauCeti.HasFiniteMoment 2 μ`). -/
theorem hasFiniteMoment_two_of_klDiv_ne_top_of_integrable_exp_sq
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x : E ↦ Real.exp (α * ‖x‖ ^ 2)) ν) :
    TauCeti.HasFiniteMoment 2 μ := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hklFun : Integrable (fun x : E ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  have hdom : Integrable (fun x : E ↦ (μ.rnDeriv ν x).toReal * (α * ‖x‖ ^ 2)) ν := by
    have hrn_meas : AEStronglyMeasurable (fun x : E ↦ (μ.rnDeriv ν x).toReal) ν :=
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal.aestronglyMeasurable
    have hquad_meas : AEStronglyMeasurable (fun x : E ↦ α * ‖x‖ ^ 2) ν :=
      (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable
    refine (hklFun.add hexp).mono' (hrn_meas.mul hquad_meas) (ae_of_all _ fun x ↦ ?_)
    have hr_nn : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have hprod_nn : 0 ≤ (μ.rnDeriv ν x).toReal * (α * ‖x‖ ^ 2) := by positivity
    rw [Real.norm_of_nonneg hprod_nn]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun hr_nn (α * ‖x‖ ^ 2)
    simp only [Pi.add_apply]
    linarith
  have hrn_sq : Integrable (fun x : E ↦ (μ.rnDeriv ν x).toReal * ‖x‖ ^ 2) ν := by
    have heq : (fun x : E ↦ (μ.rnDeriv ν x).toReal * ‖x‖ ^ 2) =
        fun x : E ↦ α⁻¹ * ((μ.rnDeriv ν x).toReal * (α * ‖x‖ ^ 2)) := by
      ext x
      field_simp [hα.ne']
    rw [heq]
    exact hdom.const_mul α⁻¹
  have hsq_μ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hμν).1 hrn_sq
  have hid_mem : MemLp (id : E → E) 2 μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hsq_μ
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, hid_mem.congr_eNorm
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)⟩
  simp only [edist_zero_left, eNorm_eq_nnNorm, id_eq]
  rfl

end MeasureTheory

/-- Every strongly log-concave probability measure `logConcaveMeasure V` (`0 < lam`) has an
integrable quadratic exponential `x ↦ exp (α * ‖x‖ ^ 2)` for some `α > 0`. -/
theorem StrongConvexOn.integrable_exp_mul_norm_sq_logConcaveMeasure
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V) :
    ∃ α : ℝ, 0 < α ∧
      Integrable (fun x : E ↦ Real.exp (α * ‖x‖ ^ 2)) (logConcaveMeasure V) := by
  obtain ⟨C, β, hC, hβ, hbound⟩ := hV.exists_gaussian_envelope_logConcaveDensity hlam
  refine ⟨β / 2, half_pos hβ, ?_⟩
  have hβ2 : 0 < β / 2 := half_pos hβ
  have hgauss : Integrable (fun x : E ↦ C * Real.exp (-(β / 2) * ‖x‖ ^ 2)) volume := by
    have hc : Integrable (fun x : E ↦
        Complex.exp (-((β / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := ((β / 2 : ℝ) : ℂ))
        (by simpa using hβ2) 0 0
    have hnorm : ∀ x : E,
        ‖Complex.exp (-((β / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))‖ =
          Real.exp (-(β / 2) * ‖x‖ ^ 2) := fun x ↦ by
      rw [zero_mul, add_zero, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, ← Complex.ofReal_pow]
    exact (hc.norm.congr (ae_of_all _ hnorm)).const_mul C
  rw [logConcaveMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    hV.continuous_logConcaveDensity.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hgauss.mono'
    ((hV.continuous_logConcaveDensity.measurable.ennreal_ofReal.ennreal_toReal.smul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).measurable).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hlam x).le]
  calc logConcaveDensity V x * Real.exp ((β / 2) * ‖x‖ ^ 2)
      ≤ C * Real.exp (-β * ‖x‖ ^ 2) * Real.exp ((β / 2) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hbound x) (Real.exp_pos _).le
    _ = C * Real.exp (-(β / 2) * ‖x‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end MomentInheritance

section BobkovLedouxT2

private lemma strongConvexOn_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {lam : ℝ} (hV : StrongConvexOn Set.univ lam V) (c : ℝ) :
    StrongConvexOn Set.univ lam (fun x ↦ V x + c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hV.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hsum : a * (V x + c) + b * (V y + c) = a * V x + b * V y + (a + b) * c := by ring
  rw [hsum, hab, one_mul]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_exp_bdd_mul_exp_neg {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hV : StrongConvexOn Set.univ lam V) (f : E →ᵇ ℝ) (c : ℝ) :
    Integrable (fun x : E ↦ Real.exp (c * f x - V x)) volume := by
  have hexp_neg : Integrable (fun x : E ↦ Real.exp (-V x)) volume :=
    hV.integrable_exp_neg hlam
  have hcont : Continuous (fun x : E ↦ Real.exp (c * f x - V x)) :=
    Real.continuous_exp.comp ((continuous_const.mul f.continuous).sub hV.continuous_of_univ)
  refine (hexp_neg.const_mul (Real.exp (|c| * ‖f‖))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hfx : c * f x ≤ |c| * ‖f‖ := by
    have hnorm : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
    calc c * f x ≤ |c * f x| := le_abs_self _
      _ = |c| * |f x| := abs_mul c (f x)
      _ ≤ |c| * ‖f‖ := mul_le_mul_of_nonneg_left hnorm (abs_nonneg c)
  linarith

private lemma dual_pair_le_of_strongConvexOn_withDensity
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {ν : Measure E} (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    [IsProbabilityMeasure ν] {μ : Measure E} [IsProbabilityMeasure μ] (hkl : klDiv μ ν ≠ ∞)
    (φ ψ : E →ᵇ ℝ) (hfeas : IsWassersteinLipschitzDualFeasible 2 φ ψ) :
    ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν ≤ (2 / lam) * (klDiv μ ν).toReal := by
  have hfeas_pt : ∀ x y : E, φ x + ψ y ≤ ‖x - y‖ ^ 2 := by
    intro x y
    have hpt := (isWassersteinLipschitzDualFeasible_def.1 hfeas).2.2 x y
    simpa only [Real.rpow_two, dist_eq_norm] using hpt
  have hV_cont : Continuous V := hV.continuous_of_univ
  have hν_1 : ∫⁻ z : E, ENNReal.ofReal (Real.exp (-V z)) ∂volume = 1 := by
    have hu : ν univ = 1 := measure_univ
    rwa [hν_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hθ_bound : ∀ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 →
      θ * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ (klDiv μ ν).toReal := fun θ hθ ↦ by
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : θ ≤ 1 := hθ.2.le
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    let A : ℝ := θ * lam / 2
    let B : ℝ := (1 - θ) * lam / 2
    let f₁ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (A * φ x - V x))
    let g₁ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (B * ψ y - V y))
    let h₁ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-V z))
    have hf₁ : Measurable f₁ :=
      (Real.continuous_exp.comp
        ((continuous_const.mul φ.continuous).sub hV_cont)).measurable.ennreal_ofReal
    have hg₁ : Measurable g₁ :=
      (Real.continuous_exp.comp
        ((continuous_const.mul ψ.continuous).sub hV_cont)).measurable.ennreal_ofReal
    have hh₁ : Measurable h₁ :=
      (Real.continuous_exp.comp hV_cont.neg).measurable.ennreal_ofReal
    have hpt : ∀ x y : E,
        (f₁ x).rpow (1 - θ) * (g₁ y).rpow θ ≤ h₁ ((1 - θ) • x + θ • y) := by
      intro x y
      simp only [f₁, g₁, h₁, ENNReal.rpow_eq_pow]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h1θ.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ0,
        ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsc := hV.2 (mem_univ x) (mem_univ y) h1θ.le hθ0 (by ring)
      simp only [smul_eq_mul] at hsc
      have hφψ := hfeas_pt x y
      have hcoeff : (A * φ x - V x) * (1 - θ) + (B * ψ y - V y) * θ =
          (lam * θ * (1 - θ) / 2) * (φ x + ψ y) - ((1 - θ) * V x + θ * V y) := by
        dsimp only [A, B]; ring
      rw [hcoeff]
      have hmul : (lam * θ * (1 - θ) / 2) * (φ x + ψ y) ≤
          (lam * θ * (1 - θ) / 2) * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hφψ (by positivity)
      linarith
    have hPL := (Measure.hasPrekopaLeindler_def _ _).mp
      (TauCeti.hasPrekopaLeindler_volume E hθ0 hθ1) hf₁ hg₁ hh₁ hpt
    rw [hν_1] at hPL
    have hI_f_int : Integrable (fun x : E ↦ Real.exp (A * φ x)) ν := by
      rw [hν_eq, integrable_withDensity_iff_integrable_smul₀'
        hh₁.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integrable_exp_bdd_mul_exp_neg hlam hV φ A).congr (ae_of_all _ fun x ↦ ?_)
      simp only [h₁, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring
    have hI_g_int : Integrable (fun y : E ↦ Real.exp (B * ψ y)) ν := by
      rw [hν_eq, integrable_withDensity_iff_integrable_smul₀'
        hh₁.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integrable_exp_bdd_mul_exp_neg hlam hV ψ B).congr (ae_of_all _ fun y ↦ ?_)
      simp only [h₁, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring
    have hI_f_eq : ∫⁻ x : E, f₁ x ∂volume =
        ENNReal.ofReal (∫ x : E, Real.exp (A * φ x) ∂ν) := by
      have hexp_f_meas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (A * φ x))) :=
        (Real.continuous_exp.comp (continuous_const.mul φ.continuous)).measurable.ennreal_ofReal
      have hf_eq : f₁ = h₁ * fun x : E ↦ ENNReal.ofReal (Real.exp (A * φ x)) := by
        ext x
        simp only [f₁, h₁, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      rw [hf_eq, ← lintegral_withDensity_eq_lintegral_mul _ hh₁ hexp_f_meas,
        ← hν_eq, ← ofReal_integral_eq_lintegral_ofReal hI_f_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hI_g_eq : ∫⁻ y : E, g₁ y ∂volume =
        ENNReal.ofReal (∫ y : E, Real.exp (B * ψ y) ∂ν) := by
      have hexp_g_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (B * ψ y))) :=
        (Real.continuous_exp.comp (continuous_const.mul ψ.continuous)).measurable.ennreal_ofReal
      have hg_eq : g₁ = h₁ * fun y : E ↦ ENNReal.ofReal (Real.exp (B * ψ y)) := by
        ext y
        simp only [g₁, h₁, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      rw [hg_eq, ← lintegral_withDensity_eq_lintegral_mul _ hh₁ hexp_g_meas,
        ← hν_eq, ← ofReal_integral_eq_lintegral_ofReal hI_g_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    let If : ℝ := ∫ x : E, Real.exp (A * φ x) ∂ν
    let Ig : ℝ := ∫ y : E, Real.exp (B * ψ y) ∂ν
    have hIf_pos : 0 < If := integral_exp_pos hI_f_int
    have hIg_pos : 0 < Ig := integral_exp_pos hI_g_int
    have hprod_le : If ^ (1 - θ) * Ig ^ θ ≤ 1 := by
      rw [hI_f_eq, hI_g_eq, ENNReal.ofReal_rpow_of_nonneg hIf_pos.le h1θ.le,
        ENNReal.ofReal_rpow_of_nonneg hIg_pos.le hθ0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hIf_pos.le _), ← ENNReal.ofReal_one] at hPL
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hPL
    have hlog_sum : (1 - θ) * Real.log If + θ * Real.log Ig ≤ 0 := by
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hIf_pos _)
        (Real.rpow_pos_of_pos hIg_pos _)) hprod_le
      rw [Real.log_mul (Real.rpow_pos_of_pos hIf_pos _).ne'
        (Real.rpow_pos_of_pos hIg_pos _).ne',
        Real.log_rpow hIf_pos, Real.log_rpow hIg_pos, Real.log_one] at hlog
      exact hlog
    have hDV : A * ∫ x, φ x ∂μ - Real.log If ≤ (klDiv μ ν).toReal := by
      have hφ_int_μ : Integrable (fun x : E ↦ A * φ x) μ := (φ.integrable μ).const_mul A
      have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hφ_int_μ hI_f_int
      rw [integral_const_mul, ← ENNReal.ofReal_toReal hkl] at hdv
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hdv
    have hJensen : B * ∫ y, ψ y ∂ν ≤ Real.log Ig := by
      let m : ℝ := ∫ y : E, B * ψ y ∂ν
      have hψ_int : Integrable (fun y : E ↦ B * ψ y) ν := (ψ.integrable ν).const_mul B
      have hpt_j : ∀ y : E, 1 + (B * ψ y - m) ≤ Real.exp (-m) * Real.exp (B * ψ y) := fun y ↦ by
        have h := Real.add_one_le_exp (B * ψ y - m)
        rw [sub_eq_neg_add, Real.exp_add] at h
        linarith
      have hlin_int : Integrable (fun y : E ↦ 1 + (B * ψ y - m)) ν :=
        (integrable_const 1).add (hψ_int.sub (integrable_const m))
      have hint_j := integral_mono hlin_int (hI_g_int.const_mul (Real.exp (-m))) hpt_j
      have hlhs_eq : ∫ y : E, (1 + (B * ψ y - m)) ∂ν = 1 := by
        rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ B * ψ y - m)
            (integrable_const 1) (hψ_int.sub (integrable_const m)),
          integral_sub (f := fun y ↦ B * ψ y) (g := fun _ ↦ m) hψ_int (integrable_const m),
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
        change 1 + (m - m) = 1
        rw [sub_self, add_zero]
      rw [hlhs_eq, integral_const_mul] at hint_j
      have hexp_m : Real.exp m ≤ Ig := by
        have hmul := mul_le_mul_of_nonneg_left hint_j (Real.exp_pos m).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
        exact hmul
      have hm_eq : m = B * ∫ y, ψ y ∂ν := integral_const_mul B ψ
      rw [← hm_eq]
      exact (Real.log_exp m).symm.trans_le (Real.log_le_log (Real.exp_pos m) hexp_m)
    have hcomb : (1 - θ) * (A * ∫ x, φ x ∂μ - (klDiv μ ν).toReal) +
        θ * (B * ∫ y, ψ y ∂ν) ≤ 0 := by
      have h1 : (1 - θ) * (A * ∫ x, φ x ∂μ - (klDiv μ ν).toReal) ≤ (1 - θ) * Real.log If :=
        mul_le_mul_of_nonneg_left (by linarith) h1θ.le
      have h2 : θ * (B * ∫ y, ψ y ∂ν) ≤ θ * Real.log Ig :=
        mul_le_mul_of_nonneg_left hJensen hθ0
      linarith
    have hfactor : (1 - θ) * (θ * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν)) ≤
        (1 - θ) * (klDiv μ ν).toReal := by
      have heq1 : (1 - θ) * (A * ∫ x, φ x ∂μ - (klDiv μ ν).toReal) + θ * (B * ∫ y, ψ y ∂ν) =
          (1 - θ) * (θ * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν)) -
            (1 - θ) * (klDiv μ ν).toReal := by
        dsimp only [A, B]; ring
      linarith
    exact le_of_mul_le_mul_left hfactor h1θ
  have htend : Tendsto (fun θ : ℝ ↦ θ * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν))
      (𝓝[<] 1) (𝓝 (1 * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν))) :=
    (((continuous_id.mul continuous_const).mul continuous_const).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hlim : 1 * (lam / 2) * (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ (klDiv μ ν).toReal := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
    exact hθ_bound θ hθ
  rw [one_mul] at hlim
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < lam)]
  linarith

private lemma logConcaveMeasure_eq_withDensity_of_withDensity_prob
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {ν : Measure E} (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    [IsProbabilityMeasure ν] :
    ν = logConcaveMeasure V := by
  have hint : Integrable (fun x : E ↦ Real.exp (-V x)) volume := hV.integrable_exp_neg hlam
  have hZ_enn : ENNReal.ofReal (logConcavePartition V) = 1 := by
    rw [logConcavePartition_def,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hu : ν univ = 1 := measure_univ
    rwa [hν_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hZ : logConcavePartition V = 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (hV.logConcavePartition_pos hlam).le
      zero_le_one] at hZ_enn
    exact hZ_enn
  rw [hν_eq, logConcaveMeasure_def]
  congr 1 with x
  rw [logConcaveDensity_apply, hZ, inv_one, one_mul]

/-- **Bobkov–Ledoux Prékopa–Leindler `T₂(λ⁻¹)` theorem** for a normalized exponential potential
measure `ν = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))` with `0 < lam` and
`StrongConvexOn Set.univ lam V`: `ν` satisfies
`HasQuadraticTransportEntropy ν (Real.toNNReal (1 / lam))`. -/
theorem StrongConvexOn.hasQuadraticTransportEntropy_of_withDensity
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {ν : Measure E} (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    [IsProbabilityMeasure ν] :
    HasQuadraticTransportEntropy ν (Real.toNNReal (1 / lam)) := by
  have hν_lcm : ν = logConcaveMeasure V :=
    logConcaveMeasure_eq_withDensity_of_withDensity_prob hlam hV hν_eq
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := by
    rw [hν_lcm]
    exact hV.hasFiniteMoment_logConcaveMeasure hlam ENNReal.ofNat_ne_top
  obtain ⟨α, hα, hexp_lcm⟩ := hV.integrable_exp_mul_norm_sq_logConcaveMeasure hlam
  have hexp_ν : Integrable (fun x : E ↦ Real.exp (α * ‖x‖ ^ 2)) ν := by rwa [hν_lcm]
  rw [hasQuadraticTransportEntropy_iff]
  intro μ hμ hkl
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ :=
    hasFiniteMoment_two_of_klDiv_ne_top_of_integrable_exp_sq hkl hα hexp_ν
  have hsSup : (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal ≤
      (2 / lam) * (klDiv μ ν).toReal := by
    have hsup_eq := wassersteinEDist_rpow_toReal_eq_sSup_boundedLipschitz
      (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hμ_mom hν_mom
    rw [ENNReal.toReal_ofNat] at hsup_eq
    rw [hsup_eq]
    refine csSup_le ⟨0, BoundedContinuousFunction.const E 0, BoundedContinuousFunction.const E 0,
      isWassersteinLipschitzDualFeasible_zero 2, TauCeti.kantorovichDualValue_zero⟩ ?_
    rintro r ⟨φ, ψ, hfeas, rfl⟩
    rw [TauCeti.kantorovichDualValue_def]
    exact dual_pair_le_of_strongConvexOn_withDensity hlam hV hν_eq hkl φ ψ hfeas
  have hW_ne_top : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) <|
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ_mom).1 hν_mom
  have heq_lhs : TauCeti.wassersteinEDist 2 μ ν ^ 2 =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal) := by
    rw [← ENNReal.rpow_two, ENNReal.ofReal_toReal hW_ne_top]
  have heq_rhs : 2 * (Real.toNNReal (1 / lam) : ℝ≥0∞) * klDiv μ ν =
      ENNReal.ofReal ((2 / lam) * (klDiv μ ν).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hkl,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
  rw [heq_lhs, heq_rhs]
  exact ENNReal.ofReal_le_ofReal hsSup

/-- Unconditional extended-real Bobkov–Ledoux `T₂(λ⁻¹)` inequality (no `klDiv ≠ ∞` hypothesis
needed): `W₂(μ, ν)^2 ≤ ENNReal.ofReal (2 / lam) * klDiv μ ν`. -/
theorem StrongConvexOn.wassersteinEDist_two_sq_le_of_withDensity
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {ν : Measure E} (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    [IsProbabilityMeasure ν] (μ : Measure E) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ ENNReal.ofReal (2 / lam) * klDiv μ ν := by
  have hT := hV.hasQuadraticTransportEntropy_of_withDensity hlam hν_eq
  have hres := hT.wassersteinEDist_sq_le_of_pos (Real.toNNReal_pos.mpr (div_pos one_pos hlam)) μ
  have hcoeff : 2 * (Real.toNNReal (1 / lam) : ℝ≥0∞) = ENNReal.ofReal (2 / lam) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rwa [hcoeff] at hres

/-- Real-valued Bobkov–Ledoux `T₂(λ⁻¹)` inequality for a strongly log-concave `withDensity`
probability measure when `klDiv μ ν ≠ ∞`. -/
theorem StrongConvexOn.toReal_wassersteinEDist_two_sq_le_of_withDensity
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {ν : Measure E} (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    [IsProbabilityMeasure ν] {μ : Measure E} [IsProbabilityMeasure μ] (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal ≤ (2 / lam) * (klDiv μ ν).toReal := by
  have hle := hV.wassersteinEDist_two_sq_le_of_withDensity hlam hν_eq μ
  rw [ENNReal.rpow_two]
  have hrhs_ne_top : ENNReal.ofReal (2 / lam) * klDiv μ ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- **Bobkov–Ledoux `T₂(λ⁻¹)` theorem for `logConcaveMeasure V`**: if `0 < lam` and
`StrongConvexOn Set.univ lam V`, then `logConcaveMeasure V` satisfies
`HasQuadraticTransportEntropy (logConcaveMeasure V) (Real.toNNReal (1 / lam))` (direct
Prékopa–Leindler proof, avoiding `OttoVillaniExt`). -/
theorem StrongConvexOn.hasQuadraticTransportEntropy_logConcave
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V) :
    HasQuadraticTransportEntropy (logConcaveMeasure V) (Real.toNNReal (1 / lam)) := by
  have hprob : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hlam
  have hZpos : 0 < logConcavePartition V := hV.logConcavePartition_pos hlam
  let V' : E → ℝ := fun x ↦ V x + Real.log (logConcavePartition V)
  have hV' : StrongConvexOn Set.univ lam V' := strongConvexOn_add_const hV _
  have hν_eq : logConcaveMeasure V =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V' x)) := by
    rw [logConcaveMeasure_def]
    congr 1 with x
    rw [logConcaveDensity_apply]
    congr 1
    rw [show -V' x = -Real.log (logConcavePartition V) + -V x by dsimp [V']; ring,
      Real.exp_add, Real.exp_neg (Real.log (logConcavePartition V)), Real.exp_log hZpos]
  exact hV'.hasQuadraticTransportEntropy_of_withDensity hlam hν_eq

/-- Unconditional extended-real Bobkov–Ledoux `T₂(λ⁻¹)` inequality for `logConcaveMeasure V`:
`W₂(μ, logConcaveMeasure V)^2 ≤ ENNReal.ofReal (2 / lam) * klDiv μ (logConcaveMeasure V)`. -/
theorem StrongConvexOn.wassersteinEDist_two_sq_le_logConcaveMeasure
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ (logConcaveMeasure V) ^ 2 ≤
      ENNReal.ofReal (2 / lam) * klDiv μ (logConcaveMeasure V) := by
  have hT := hV.hasQuadraticTransportEntropy_logConcave hlam
  have hres := hT.wassersteinEDist_sq_le_of_pos (Real.toNNReal_pos.mpr (div_pos one_pos hlam)) μ
  have hcoeff : 2 * (Real.toNNReal (1 / lam) : ℝ≥0∞) = ENNReal.ofReal (2 / lam) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rwa [hcoeff] at hres

/-- Real-valued Bobkov–Ledoux `T₂(λ⁻¹)` inequality for `logConcaveMeasure V` when
`klDiv μ (logConcaveMeasure V) ≠ ∞`. -/
theorem StrongConvexOn.toReal_wassersteinEDist_two_sq_le_logConcaveMeasure
    {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hV : StrongConvexOn Set.univ lam V)
    {μ : Measure E} [IsProbabilityMeasure μ] (hkl : klDiv μ (logConcaveMeasure V) ≠ ∞) :
    (TauCeti.wassersteinEDist 2 μ (logConcaveMeasure V) ^ (2 : ℝ)).toReal ≤
      (2 / lam) * (klDiv μ (logConcaveMeasure V)).toReal := by
  have hle := hV.wassersteinEDist_two_sq_le_logConcaveMeasure hlam μ
  rw [ENNReal.rpow_two]
  have hrhs_ne_top : ENNReal.ofReal (2 / lam) * klDiv μ (logConcaveMeasure V) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

end BobkovLedouxT2

section MeanShift

namespace MeasureTheory

/-- **Multivariate mean-shift `W₂²` lower bound**: on any separable real inner product space, the
squared norm of the mean difference `‖∫ x, x ∂μ - ∫ y, y ∂ν‖ ^ 2` is bounded above by
`(W₂(μ, ν) ^ 2).toReal`. -/
theorem norm_integral_sub_sq_le_wassersteinEDist_two_sq_toReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ‖∫ x, x ∂μ - ∫ y, y ∂ν‖ ^ 2 ≤ (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal := by
  let z : E := ∫ x, x ∂μ - ∫ y, y ∂ν
  change ‖z‖ ^ 2 ≤ _
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, norm_zero, sq, mul_zero]
    exact ENNReal.toReal_nonneg
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : E := ‖z‖⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    let L : E →L[ℝ] ℝ := innerSL ℝ u
    have hL_lip : LipschitzWith 1 L := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show L x - L y = ⟪u, x - y⟫ by simp [L, inner_sub_right]]
      calc |⟪u, x - y⟫| ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
        _ = ‖x - y‖ := by rw [hu_norm, one_mul]
    have hL_meas : Measurable (L : E → ℝ) := L.continuous.measurable
    have hμ_id : Integrable (id : E → E) μ :=
      (hasFiniteMoment_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) hμ).memLp_id.integrable le_rfl
    have hν_id : Integrable (id : E → E) ν :=
      (hasFiniteMoment_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) hν).memLp_id.integrable le_rfl
    have hμL_mom : TauCeti.HasFiniteMoment 2 (μ.map L) :=
      hμ.map (fun _ ↦ measurable_edist_right) hL_meas hL_lip
    have hνL_mom : TauCeti.HasFiniteMoment 2 (ν.map L) :=
      hν.map (fun _ ↦ measurable_edist_right) hL_meas hL_lip
    have hmean_μ : ∫ t : ℝ, t ∂(μ.map L) = L (∫ x, x ∂μ) :=
      (integral_map hL_meas.aemeasurable measurable_id.aestronglyMeasurable).trans
        (L.integral_comp_comm hμ_id)
    have hmean_ν : ∫ t : ℝ, t ∂(ν.map L) = L (∫ y, y ∂ν) :=
      (integral_map hL_meas.aemeasurable measurable_id.aestronglyMeasurable).trans
        (L.integral_comp_comm hν_id)
    have hdiff : ∫ t : ℝ, t ∂(μ.map L) - ∫ t : ℝ, t ∂(ν.map L) = ‖z‖ := by
      rw [hmean_μ, hmean_ν, ← map_sub]
      change ⟪u, z⟫ = ‖z‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ by field_simp [hz_pos.ne']]
    have h1d := mean_sub_sq_le_wassersteinEDist_two_sq_toReal hμL_mom hνL_mom
    rw [hdiff] at h1d
    have hpush : TauCeti.wassersteinEDist 2 (μ.map L) (ν.map L) ≤
        1 * TauCeti.wassersteinEDist 2 μ ν := by
      simpa using TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist hL_meas hL_lip μ ν
    rw [one_mul] at hpush
    have hW_ne_top : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) <|
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hμ).1 hν
    have hpow : TauCeti.wassersteinEDist 2 (μ.map L) (ν.map L) ^ (2 : ℝ) ≤
        TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hpush (by norm_num)
    exact h1d.trans (ENNReal.toReal_mono hW_ne_top hpow)

end MeasureTheory

/-- **KL-to-mean-square shift bound for strongly log-concave measures**: if `0 < lam` and
`StrongConvexOn Set.univ lam V`, then for every probability measure `μ` with finite relative
entropy against `logConcaveMeasure V`,
`‖∫ x, x ∂μ - ∫ y, y ∂(logConcaveMeasure V)‖ ^ 2 ≤
  (2 / lam) * (klDiv μ (logConcaveMeasure V)).toReal`. -/
theorem StrongConvexOn.norm_integral_sub_sq_le_two_div_mul_klDiv_logConcave
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {V : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hV : StrongConvexOn Set.univ lam V) {μ : Measure E} [IsProbabilityMeasure μ]
    (hkl : klDiv μ (logConcaveMeasure V) ≠ ∞) :
    ‖∫ x, x ∂μ - ∫ y, y ∂(logConcaveMeasure V)‖ ^ 2 ≤
      (2 / lam) * (klDiv μ (logConcaveMeasure V)).toReal := by
  have hprob : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hlam
  obtain ⟨α, hα, hexp⟩ := hV.integrable_exp_mul_norm_sq_logConcaveMeasure hlam
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ :=
    hasFiniteMoment_two_of_klDiv_ne_top_of_integrable_exp_sq hkl hα hexp
  have hν_mom : TauCeti.HasFiniteMoment 2 (logConcaveMeasure V) :=
    hV.hasFiniteMoment_logConcaveMeasure hlam ENNReal.ofNat_ne_top
  exact (norm_integral_sub_sq_le_wassersteinEDist_two_sq_toReal hμ_mom hν_mom).trans
    (hV.toReal_wassersteinEDist_two_sq_le_logConcaveMeasure hlam hkl)

end MeanShift

namespace ProbabilityTheory

section StdGaussianPotential

/-- The canonical quadratic potential `V(x) = ‖x‖² / 2 + (d / 2) * log (2π)` whose normalized
exponential density is `stdGaussian E`. -/
def stdGaussianPotential (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : ℝ :=
  ‖x‖ ^ 2 / 2 + (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi)

/-- Definitional unfolding of `ProbabilityTheory.stdGaussianPotential`. -/
theorem stdGaussianPotential_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    stdGaussianPotential E =
      fun x : E ↦ ‖x‖ ^ 2 / 2 + (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.stdGaussianPotential`. -/
@[simp, grind =]
theorem stdGaussianPotential_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) :
    stdGaussianPotential E x =
      ‖x‖ ^ 2 / 2 + (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) := by
  rfl

/-- The standard Gaussian potential is `1`-strongly convex. -/
theorem strongConvexOn_stdGaussianPotential (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ 1 (stdGaussianPotential E) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  have hconst : (fun x : E ↦ stdGaussianPotential E x - (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun _ : E ↦ (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) := by
    ext x
    rw [stdGaussianPotential_apply]
    ring
  rw [hconst]
  exact convexOn_const _ convex_univ

end StdGaussianPotential

section GaussianSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Identification of `stdGaussian E` as `logConcaveMeasure (stdGaussianPotential E)`. -/
theorem stdGaussian_eq_logConcaveMeasure_stdGaussianPotential :
    stdGaussian E = logConcaveMeasure (stdGaussianPotential E) := by
  have hwith : stdGaussian E =
      volume.withDensity fun x : E ↦ ENNReal.ofReal (Real.exp (-stdGaussianPotential E x)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    congr 1 with x
    congr 1
    rw [stdGaussianPotential_apply, neg_add, Real.exp_add,
      show -((Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi)) =
        Real.log (2 * Real.pi) * (-(Module.finrank ℝ E : ℝ) / 2) by ring,
      ← Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi), mul_comm, neg_div]
  exact logConcaveMeasure_eq_withDensity_of_withDensity_prob zero_lt_one
    (strongConvexOn_stdGaussianPotential E) hwith

/-- **Talagrand's `T₂(L² s)` inequality for Lipschitz images of Gaussian laws**: if
`F : E → Y` is `L`-Lipschitz and measurable into a space `Y` with measurable `edist`, then for
every `m : E` and `s ≥ 0`, `K := (stdGaussian E).map (fun x ↦ F (m + Real.sqrt s • x))` satisfies
`HasQuadraticTransportEntropy K (Real.toNNReal (L ^ 2 * s))` (including the Dirac case
`s = 0`). -/
theorem hasQuadraticTransportEntropy_lipschitz_map_stdGaussian
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) {F : E → Y} {L : ℝ≥0}
    (hF_meas : Measurable F) (hF_lip : LipschitzWith L F) (m : E) {s : ℝ} (hs : 0 ≤ s) :
    HasQuadraticTransportEntropy
      ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x)))
      (Real.toNNReal ((L : ℝ) ^ 2 * s)) := by
  let g : E → Y := fun x ↦ F (m + Real.sqrt s • x)
  let Ls : ℝ≥0 := Real.toNNReal (Real.sqrt s)
  have hg_meas : Measurable g :=
    hF_meas.comp (measurable_const.add (continuous_const.smul continuous_id).measurable)
  have hg_lip : LipschitzWith (L * Ls) g := by
    refine hF_lip.comp (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg s)]
    simp only [Ls, Real.coe_toNNReal _ (Real.sqrt_nonneg s)]
    rfl
  have hT := (hasQuadraticTransportEntropy_stdGaussian E).map hdY hg_meas hg_lip
  have hconst : (L * Ls) ^ 2 * 1 = Real.toNNReal ((L : ℝ) ^ 2 * s) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_pow, Ls,
      Real.coe_toNNReal _ (Real.sqrt_nonneg s),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hs), mul_one, mul_pow, Real.sq_sqrt hs]
  simpa only [hconst] using hT

/-- **Quadratic Wasserstein–entropy bound for Lipschitz Gaussian images** (for any probability
measure `η` with `klDiv η K ≠ ∞`, covering `s = 0` and `L = 0`). -/
theorem wassersteinEDist_two_sq_le_lipschitz_map_stdGaussian
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) {F : E → Y} {L : ℝ≥0}
    (hF_meas : Measurable F) (hF_lip : LipschitzWith L F) (m : E) {s : ℝ} (hs : 0 ≤ s)
    {η : Measure Y} [IsProbabilityMeasure η]
    (hkl : klDiv η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) ≠ ∞) :
    TauCeti.wassersteinEDist 2 η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) ^ 2 ≤
      ENNReal.ofReal (2 * (L : ℝ) ^ 2 * s) *
        klDiv η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) := by
  have hT := hasQuadraticTransportEntropy_lipschitz_map_stdGaussian hdY hF_meas hF_lip m hs
  have hle := hT.wassersteinEDist_sq_le η hkl
  have hcoeff : 2 * (Real.toNNReal ((L : ℝ) ^ 2 * s) : ℝ≥0∞) =
      ENNReal.ofReal (2 * (L : ℝ) ^ 2 * s) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rwa [hcoeff] at hle

/-- Real-valued quadratic Wasserstein–entropy bound for Lipschitz Gaussian images (`klDiv η K ≠ ∞`,
covering `s = 0` and `L = 0`). -/
theorem toReal_wassersteinEDist_two_sq_le_lipschitz_map_stdGaussian
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) {F : E → Y} {L : ℝ≥0}
    (hF_meas : Measurable F) (hF_lip : LipschitzWith L F) (m : E) {s : ℝ} (hs : 0 ≤ s)
    {η : Measure Y} [IsProbabilityMeasure η]
    (hkl : klDiv η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) ≠ ∞) :
    (TauCeti.wassersteinEDist 2 η
        ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) ^ (2 : ℝ)).toReal ≤
      2 * (L : ℝ) ^ 2 * s *
        (klDiv η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x)))).toReal := by
  have hle := wassersteinEDist_two_sq_le_lipschitz_map_stdGaussian hdY hF_meas hF_lip m hs hkl
  rw [ENNReal.rpow_two]
  have hrhs_ne_top : ENNReal.ofReal (2 * (L : ℝ) ^ 2 * s) *
      klDiv η ((stdGaussian E).map (fun x : E ↦ F (m + Real.sqrt s • x))) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Unconditional extended-real Talagrand `T₂(v)` inequality for univariate Gaussian laws
`gaussianReal m v` (`v : ℝ≥0`), handling both `v > 0` and the Dirac case `v = 0` (when
`klDiv μ (gaussianReal m 0) ≠ ∞`). -/
theorem wassersteinEDist_two_sq_le_two_mul_klDiv_gaussianReal (m : ℝ) {v : ℝ≥0}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hkl : klDiv μ (gaussianReal m v) ≠ ∞) :
    TauCeti.wassersteinEDist 2 μ (gaussianReal m v) ^ 2 ≤
      2 * (v : ℝ≥0∞) * klDiv μ (gaussianReal m v) :=
  (hasQuadraticTransportEntropy_gaussianReal m v).wassersteinEDist_sq_le μ hkl

/-- Real-valued mean-shift bound against `stdGaussian E`:
`‖∫ x, x ∂μ‖ ^ 2 ≤ 2 * (klDiv μ (stdGaussian E)).toReal` whenever `klDiv μ (stdGaussian E) ≠ ∞`. -/
theorem norm_integral_sub_sq_le_two_mul_klDiv_stdGaussian
    {μ : Measure E} [IsProbabilityMeasure μ] (hkl : klDiv μ (stdGaussian E) ≠ ∞) :
    ‖∫ x, x ∂μ‖ ^ 2 ≤ 2 * (klDiv μ (stdGaussian E)).toReal := by
  have hmean0 : ∫ y : E, y ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  have heq := stdGaussian_eq_logConcaveMeasure_stdGaussianPotential (E := E)
  have hbd := (strongConvexOn_stdGaussianPotential
    E).norm_integral_sub_sq_le_two_div_mul_klDiv_logConcave zero_lt_one (μ := μ) (heq ▸ hkl)
  rw [← heq, hmean0, sub_zero, div_one] at hbd
  exact hbd

/-- Real-valued mean-shift bound against univariate `gaussianReal m v`:
`(∫ x, x ∂μ - m) ^ 2 ≤ 2 * v * (klDiv μ (gaussianReal m v)).toReal` whenever `klDiv ≠ ∞`. -/
theorem abs_integral_sub_sq_le_two_mul_klDiv_gaussianReal (m : ℝ) {v : ℝ≥0}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hkl : klDiv μ (gaussianReal m v) ≠ ∞) :
    (∫ x, x ∂μ - m) ^ 2 ≤ 2 * (v : ℝ) * (klDiv μ (gaussianReal m v)).toReal := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [NNReal.coe_zero, mul_zero, zero_mul]
    rw [gaussianReal_zero_var] at hkl
    have hμν : μ ≪ Measure.dirac m := (klDiv_ne_top_iff.1 hkl).1
    have hμ_eq : μ = Measure.dirac m := by
      ext s hs
      by_cases hm : m ∈ s
      · have hc : m ∉ sᶜ := fun h ↦ h hm
        have hdir0 : Measure.dirac m sᶜ = 0 := by simp [Measure.dirac_apply' _ hs.compl, hc]
        have hμ0 : μ sᶜ = 0 := hμν hdir0
        have hdir1 : Measure.dirac m s = 1 := by simp [Measure.dirac_apply' _ hs, hm]
        have hcompl := measure_compl hs (measure_ne_top μ s)
        rw [measure_univ, hμ0] at hcompl
        have hμ1 : μ s = 1 := by
          have hsub := congrArg ENNReal.toReal hcompl
          rw [ENNReal.toReal_zero,
            ENNReal.toReal_sub_of_le (measure_mono (subset_univ s) |>.trans_eq measure_univ)
              ENNReal.one_ne_top,
            ENNReal.toReal_one] at hsub
          have hne : μ s ≠ ∞ := measure_ne_top μ s
          have hto1 : (μ s).toReal = 1 := by linarith
          rw [← ENNReal.ofReal_toReal hne, hto1, ENNReal.ofReal_one]
        rw [hμ1, hdir1]
      · have hdir0 : Measure.dirac m s = 0 := by simp [Measure.dirac_apply' _ hs, hm]
        rw [hμν hdir0, hdir0]
    rw [hμ_eq, integral_dirac, sub_self, sq, mul_zero]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let V : ℝ → ℝ := fun x ↦
      (x - m) ^ 2 / (2 * (v : ℝ)) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))
    have hV : StrongConvexOn Set.univ (v : ℝ)⁻¹ V := by
      rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
      have heq : (fun x : ℝ ↦ V x - ((v : ℝ)⁻¹ / 2) * ‖x‖ ^ 2) =
          fun x : ℝ ↦ (-m / (v : ℝ)) * x + (m ^ 2 / (2 * (v : ℝ)) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))) := by
        ext x
        rw [Real.norm_eq_abs, sq_abs]
        dsimp only [V]
        field_simp [hv_pos.ne']
        ring
      rw [heq]
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : a * (-m / (v : ℝ) * x + (m ^ 2 / (2 * (v : ℝ)) +
          1 / 2 * Real.log (2 * Real.pi * (v : ℝ)))) +
          b * (-m / (v : ℝ) * y + (m ^ 2 / (2 * (v : ℝ)) +
          1 / 2 * Real.log (2 * Real.pi * (v : ℝ)))) =
          -m / (v : ℝ) * (a * x + b * y) + (a + b) * (m ^ 2 / (2 * (v : ℝ)) +
          1 / 2 * Real.log (2 * Real.pi * (v : ℝ))) := by ring
      rw [hid, hab, one_mul]
    have hwith : gaussianReal m v =
        volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-V x)) := by
      rw [gaussianReal_of_var_ne_zero m hv]
      congr 1 with x
      rw [gaussianPDF_def]
      rw [gaussianPDFReal_def]
      have hexp : Real.exp (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)))) =
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
        rw [Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi * (v : ℝ)),
          ← Real.exp_neg]
        congr 1; ring
      dsimp only [V]
      rw [neg_add, Real.exp_add, hexp, mul_comm (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹]
      congr 3; ring
    have heq_lcm :=
      logConcaveMeasure_eq_withDensity_of_withDensity_prob (inv_pos.mpr hv_pos) hV hwith
    have hbd := hV.norm_integral_sub_sq_le_two_div_mul_klDiv_logConcave (inv_pos.mpr hv_pos)
      (μ := μ) (heq_lcm ▸ hkl)
    rw [← heq_lcm, integral_id_gaussianReal, Real.norm_eq_abs, sq_abs, div_inv_eq_mul] at hbd
    exact hbd

end GaussianSpecializations

end ProbabilityTheory

namespace MeasureTheory

section Witnesses

/-- **Positive witness**: for every `lam > 0`, the centered quadratic potential
`V(x) = (lam / 2) * ‖x‖ ^ 2` satisfies `StrongConvexOn Set.univ lam V`, and its associated
`logConcaveMeasure V` satisfies
`HasQuadraticTransportEntropy (logConcaveMeasure V) (Real.toNNReal (1 / lam))`. -/
theorem strongConvexOn_and_hasQuadraticTransportEntropy_quadratic
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {lam : ℝ} (hlam : 0 < lam) :
    StrongConvexOn Set.univ lam (fun x : E ↦ (lam / 2) * ‖x‖ ^ 2) ∧
      HasQuadraticTransportEntropy (logConcaveMeasure fun x : E ↦ (lam / 2) * ‖x‖ ^ 2)
        (Real.toNNReal (1 / lam)) := by
  have hV : StrongConvexOn Set.univ lam (fun x : E ↦ (lam / 2) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    simpa only [sub_self] using convexOn_const (0 : ℝ) convex_univ
  exact ⟨hV, hV.hasQuadraticTransportEntropy_logConcave hlam⟩

/-- **Sharpness negative witness**: on `ℝ`, the quadratic potential `V(x) = x ^ 2` (`lam = 2`) has
`logConcaveMeasure V = gaussianReal 0 (1 / 2)`, so it does not satisfy `T₂(c)` for any
`c < 1 / 2`. -/
theorem not_hasQuadraticTransportEntropy_logConcaveMeasure_quadratic_of_lt
    {c : ℝ≥0} (hc : (c : ℝ) < 1 / 2) :
    ¬ HasQuadraticTransportEntropy (logConcaveMeasure fun x : ℝ ↦ x ^ 2) c := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  have hV : StrongConvexOn Set.univ 2 V := by
    simpa [V, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
      (strongConvexOn_and_hasQuadraticTransportEntropy_quadratic
        ℝ (lam := 2) zero_lt_two).1
  let v : ℝ≥0 := Real.toNNReal (1 / 2)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    rw [Real.coe_toNNReal _ (by norm_num)] at h0
    norm_num at h0
  have hwith : gaussianReal 0 v = volume.withDensity fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-(V x + (1 / 2 : ℝ) * Real.log Real.pi))) := by
    rw [gaussianReal_of_var_ne_zero 0 hv]
    congr 1 with x
    rw [gaussianPDF_def]
    rw [gaussianPDFReal_def]
    dsimp only [V]
    have h2v : (2 : ℝ) * Real.pi * (v : ℝ) = Real.pi := by
      rw [Real.coe_toNNReal _ (by norm_num)]
      ring
    have hexp : Real.exp (-((1 / 2 : ℝ) * Real.log Real.pi)) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_neg]
      congr 1; ring
    rw [h2v, neg_add, Real.exp_add, hexp, sub_zero, Real.coe_toNNReal _ (by norm_num),
      mul_comm (Real.sqrt Real.pi)⁻¹]
    congr 3; ring
  have heq : gaussianReal 0 v = logConcaveMeasure V := by
    have heq' := logConcaveMeasure_eq_withDensity_of_withDensity_prob (lam := 2) zero_lt_two
      (strongConvexOn_add_const hV ((1 / 2 : ℝ) * Real.log Real.pi)) hwith
    rw [heq', logConcaveMeasure_def, logConcaveMeasure_def]
    congr 1 with x
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hpart : logConcavePartition (fun x : ℝ ↦ V x + (1 / 2 : ℝ) * Real.log Real.pi) =
        Real.exp (-((1 / 2 : ℝ) * Real.log Real.pi)) * logConcavePartition V := by
      rw [logConcavePartition_def, logConcavePartition_def, ← integral_const_mul]
      congr 1 with y
      rw [neg_add, Real.exp_add, mul_comm]
    rw [hpart, neg_add, Real.exp_add, mul_inv]
    congr 1
    have hne : Real.exp (-((1 / 2 : ℝ) * Real.log Real.pi)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  rw [← heq, hasQuadraticTransportEntropy_gaussianReal_iff]
  intro hvc
  have h12 : (1 / 2 : ℝ) ≤ (c : ℝ) := by
    have hcoe : (v : ℝ) ≤ (c : ℝ) := by exact_mod_cast hvc
    rwa [Real.coe_toNNReal _ (by norm_num)] at hcoe
  linarith

end Witnesses

end MeasureTheory

namespace ProbabilityTheory

/-- **Gaussian mean-shift equality witness**: shifting `stdGaussian ℝ` by `a` attains equality in
both `W₂²` and the mean-shift inequality with `‖∫ x, x ∂(gaussianReal a 1)‖ ^ 2 = a ^ 2 =
2 * (klDiv (gaussianReal a 1) (stdGaussian ℝ)).toReal`. -/
theorem wassersteinEDist_two_sq_stdGaussian_shift_witness (a : ℝ) :
    (TauCeti.wassersteinEDist 2 (gaussianReal a 1) (stdGaussian ℝ) ^ (2 : ℝ)).toReal = a ^ 2 ∧
      2 * (klDiv (gaussianReal a 1) (stdGaussian ℝ)).toReal = a ^ 2 ∧
      ‖∫ x : ℝ, x ∂(gaussianReal a 1)‖ ^ 2 = a ^ 2 := by
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
      gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1 with x
    rw [gaussianPDF_def]
    congr 1
    have h2pi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi), neg_div]
    rw [gaussianPDFReal_def, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
    dsimp only
    rw [NNReal.coe_one, mul_one, mul_one, sub_zero, ← h2pi]
  rw [hstd]
  obtain ⟨h1, h2⟩ := wassersteinEDist_two_sq_gaussianReal_eq_two_mul_klDiv a
  refine ⟨?_, ?_, ?_⟩
  · rw [ENNReal.rpow_two, h1, ENNReal.toReal_ofReal (sq_nonneg a)]
  · have h2r := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_ofReal (sq_nonneg a), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2r
    exact h2r.symm
  · rw [integral_id_gaussianReal, Real.norm_eq_abs, sq_abs]

end ProbabilityTheory
