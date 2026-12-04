/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BanachGaussianCM.Anderson

import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Banach-Space Gaussian Onsager–Machlup Asymptotics and Cameron–Martin Energy

This module establishes the Onsager–Machlup small-ball ratio theorem for centered Gaussian Borel
probability measures `γ` on a second-countable real Banach space `X`, connecting the Cameron–Martin
subspace `ProbabilityTheory.cameronMartinSpace γ` with exact `r → 0+` small-ball density limits:

1. **Negation-symmetrized hyperbolic cosine bounds**: on every centered ball
   `Metric.closedBall (0 : X) r`, the `γ`-integral of `exp (-f u)` equals that of `cosh (f u)` and
   satisfies `γ (B_r(0)) ≤ ∫_{B_r(0)} cosh(f) dγ ≤ exp (‖f‖ ^ 2 / 2) * γ (B_r(0))`.
2. **Support inclusion**: every Cameron–Martin point has strictly positive small-ball mass, so
   `cameronMartinSpace γ ⊆ γ.support`.
3. **Onsager–Machlup ratio limits**: defining `ProbabilityTheory.cameronMartinEnergy γ h` on
   `cameronMartinSpace γ`, for all `h₁, h₂ ∈ cameronMartinSpace γ`,
   `γ (B_r(h₁)) / γ (B_r(h₂)) → exp (cameronMartinEnergy γ h₂ - cameronMartinEnergy γ h₁)` as
   `r → 0+`.
4. **Gaussian witnesses on `ℝ`**: explicit calculation of `cameronMartinEnergy (gaussianReal 0 1)`
   and its Onsager–Machlup limit, together with a degenerate `Measure.dirac 0` separation witness.

## Main declarations

* `ProbabilityTheory.IsGaussian.setIntegral_exp_neg_closedBall_zero_eq_cosh`,
  `ProbabilityTheory.IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh`:
  negation symmetry of `exp (-f u)` over `Metric.closedBall 0 r`.
* `ProbabilityTheory.IsGaussian.measureReal_closedBall_zero_le_setIntegral_cosh`,
  `ProbabilityTheory.IsGaussian.setIntegral_cosh_closedBall_zero_le`,
  `ProbabilityTheory.IsGaussian.measure_closedBall_zero_le_setLIntegral_cosh`,
  `ProbabilityTheory.IsGaussian.setLIntegral_cosh_closedBall_zero_le`:
  two-sided hyperbolic cosine bounds over centered closed balls.
* `ProbabilityTheory.IsGaussian.measure_closedBall_covarianceRKHSEmb_pos`,
  `ProbabilityTheory.IsGaussian.covarianceRKHSEmb_mem_support`,
  `ProbabilityTheory.IsGaussian.cameronMartinSpace_subset_support`:
  strict positivity of Cameron–Martin small balls and support inclusion.
* `ProbabilityTheory.cameronMartinEnergy`, `ProbabilityTheory.cameronMartinEnergy_def`,
  `ProbabilityTheory.cameronMartinEnergy_covarianceRKHSEmb`,
  `ProbabilityTheory.cameronMartinEnergy_zero`,
  `ProbabilityTheory.cameronMartinEnergy_nonneg`:
  Cameron–Martin Onsager–Machlup energy functional.
* `ProbabilityTheory.IsGaussian.tendsto_closedBall_covarianceRKHSEmb_div_closedBall_zero`,
  `ProbabilityTheory.IsGaussian.tendsto_closedBall_div_closedBall_zero_of_mem_cameronMartinSpace`,
  `ProbabilityTheory.IsGaussian.tendsto_closedBall_div_closedBall_of_mem_cameronMartinSpace`:
  the Banach-space Gaussian Onsager–Machlup limit theorem.
* `ProbabilityTheory.banach_om_gaussianReal_witness`,
  `ProbabilityTheory.banach_om_dirac_zero_witness`:
  positive and degenerate witnesses on `ℝ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Negation-Symmetrized Hyperbolic Cosine Bounds and Support Inclusion -/

section CoshAndSupport

private lemma cosh_add_le_exp_abs_mul_cosh (a b : ℝ) :
    Real.cosh (a + b) ≤ Real.exp |a| * Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add,
    show -(a + b) = -a + -b by ring, Real.exp_add]
  have h1 : Real.exp a ≤ Real.exp |a| := Real.exp_le_exp.mpr (le_abs_self a)
  have h2 : Real.exp (-a) ≤ Real.exp |a| := Real.exp_le_exp.mpr (neg_le_abs a)
  have hb1 : 0 < Real.exp b := Real.exp_pos b
  have hb2 : 0 < Real.exp (-b) := Real.exp_pos (-b)
  linarith [mul_le_mul_of_nonneg_right h1 hb1.le, mul_le_mul_of_nonneg_right h2 hb2.le]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private lemma integrable_cosh_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    Integrable (fun u ↦ Real.cosh ((f : Lp ℝ 2 γ) u)) γ := by
  have hint_pos : Integrable (fun u ↦ Real.exp ((f : Lp ℝ 2 γ) u)) γ := by
    simpa only [one_mul] using IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f 1
  have hint_neg : Integrable (fun u ↦ Real.exp (-((f : Lp ℝ 2 γ) u))) γ := by
    simpa only [neg_one_mul] using IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f (-1)
  exact ((hint_pos.add hint_neg).div_const 2).congr
    (ae_of_all _ fun u ↦ by simp only [Pi.add_apply, Real.cosh_eq])

private lemma setIntegral_neg_closedBall_zero {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (r : ℝ) (φ : X → ℝ) :
    ∫ u in Metric.closedBall (0 : X) r, φ (-u) ∂γ =
      ∫ u in Metric.closedBall (0 : X) r, φ u ∂γ := by
  have hmp : MeasurePreserving (fun u : X ↦ -u) γ γ :=
    ⟨continuous_neg.measurable, IsGaussian.map_neg_eq_self γ hγ0⟩
  rw [← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  calc ∫ u, (Metric.closedBall (0 : X) r).indicator (fun v ↦ φ (-v)) u ∂γ
      = ∫ u, (Metric.closedBall (0 : X) r).indicator φ (-u) ∂γ := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          by_cases hu : u ∈ Metric.closedBall (0 : X) r
          · have hneg : -u ∈ Metric.closedBall (0 : X) r := by simpa using hu
            simp [Set.indicator_of_mem, hu, hneg]
          · have hneg : -u ∉ Metric.closedBall (0 : X) r := by simpa using hu
            simp [Set.indicator_of_notMem, hu, hneg]
    _ = ∫ u, (Metric.closedBall (0 : X) r).indicator φ u ∂γ :=
          hmp.integral_comp (Homeomorph.neg X).measurableEmbedding _

/-- Negation symmetry over centered closed balls: for centered Gaussian `γ` and
`f : CovarianceRKHS γ`, the `γ`-integral of `exp (-f u)` over `Metric.closedBall 0 r` equals the
integral of `Real.cosh (f u)`. -/
theorem IsGaussian.setIntegral_exp_neg_closedBall_zero_eq_cosh {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (r : ℝ) :
    ∫ u in Metric.closedBall (0 : X) r, Real.exp (-((f : Lp ℝ 2 γ) u)) ∂γ =
      ∫ u in Metric.closedBall (0 : X) r, Real.cosh ((f : Lp ℝ 2 γ) u) ∂γ := by
  have hint_pos : Integrable (fun u ↦ Real.exp ((f : Lp ℝ 2 γ) u)) γ := by
    simpa only [one_mul] using IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f 1
  have hint_neg : Integrable (fun u ↦ Real.exp (-((f : Lp ℝ 2 γ) u))) γ := by
    simpa only [neg_one_mul] using IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f (-1)
  have hneg_eq :
      ∫ u in Metric.closedBall (0 : X) r, Real.exp (-((f : Lp ℝ 2 γ) u)) ∂γ =
        ∫ u in Metric.closedBall (0 : X) r, Real.exp ((f : Lp ℝ 2 γ) u) ∂γ := by
    calc ∫ u in Metric.closedBall (0 : X) r, Real.exp (-((f : Lp ℝ 2 γ) u)) ∂γ
        = ∫ u in Metric.closedBall (0 : X) r, Real.exp (-((f : Lp ℝ 2 γ) (-u))) ∂γ :=
          (setIntegral_neg_closedBall_zero hγ0 r
            fun v ↦ Real.exp (-((f : Lp ℝ 2 γ) v))).symm
      _ = ∫ u in Metric.closedBall (0 : X) r, Real.exp ((f : Lp ℝ 2 γ) u) ∂γ := by
          refine setIntegral_congr_ae measurableSet_closedBall ?_
          filter_upwards [IsGaussian.covarianceRKHS_comp_neg_ae hγ0 f] with u hu _
          rw [hu, neg_neg]
  have hadd :
      ∫ u in Metric.closedBall (0 : X) r, Real.cosh ((f : Lp ℝ 2 γ) u) ∂γ =
        (∫ u in Metric.closedBall (0 : X) r, Real.exp ((f : Lp ℝ 2 γ) u) ∂γ +
          ∫ u in Metric.closedBall (0 : X) r, Real.exp (-((f : Lp ℝ 2 γ) u)) ∂γ) / 2 := by
    simp_rw [Real.cosh_eq, div_eq_mul_inv, integral_mul_const]
    rw [integral_add hint_pos.integrableOn hint_neg.integrableOn]
  rw [hadd, ← hneg_eq]
  ring

/-- Extended-nonnegative Lebesgue integral form of
`IsGaussian.setIntegral_exp_neg_closedBall_zero_eq_cosh`. -/
theorem IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (r : ℝ) :
    ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.exp (-((f : Lp ℝ 2 γ) u))) ∂γ =
      ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ := by
  have hint_neg : Integrable (fun u ↦ Real.exp (-((f : Lp ℝ 2 γ) u))) γ := by
    simpa only [neg_one_mul] using IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f (-1)
  have hint_cosh : Integrable (fun u ↦ Real.cosh ((f : Lp ℝ 2 γ) u)) γ :=
    integrable_cosh_covarianceRKHS hγ0 f
  rw [← ofReal_integral_eq_lintegral_ofReal hint_neg.integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hint_cosh.integrableOn
      (ae_of_all _ fun _ ↦ (Real.cosh_pos _).le),
    IsGaussian.setIntegral_exp_neg_closedBall_zero_eq_cosh hγ0 f r]

end CoshAndSupport

section CoshLower

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Lower extended-nonnegative hyperbolic cosine bound on centered closed balls. -/
theorem IsGaussian.measure_closedBall_zero_le_setLIntegral_cosh {γ : Measure X}
    (f : CovarianceRKHS γ) (r : ℝ) :
    γ (Metric.closedBall 0 r) ≤
      ∫⁻ u in Metric.closedBall (0 : X) r,
        ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ := by
  calc γ (Metric.closedBall (0 : X) r)
      = ∫⁻ _ in Metric.closedBall (0 : X) r, 1 ∂γ := by
        rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ u in Metric.closedBall (0 : X) r,
          ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ := by
        refine setLIntegral_mono' measurableSet_closedBall fun u _ ↦ ?_
        rw [← ENNReal.ofReal_one]
        have h1cosh : 1 ≤ Real.cosh ((f : Lp ℝ 2 γ) u) := by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp ((f : Lp ℝ 2 γ) u),
            Real.add_one_le_exp (-((f : Lp ℝ 2 γ) u))]
        exact ENNReal.ofReal_le_ofReal h1cosh

end CoshLower

section CoshUpper

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Upper extended-nonnegative hyperbolic cosine bound on centered closed balls, derived from the
Cameron–Martin formula and Banach-space Anderson's inequality. -/
theorem IsGaussian.setLIntegral_cosh_closedBall_zero_le {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (r : ℝ) :
    ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ ≤
      ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖f‖ ^ 2)) * γ (Metric.closedBall 0 r) := by
  have hcm := IsGaussian.measure_closedBall_eq_cameronMartin hγ0 f (covarianceRKHSEmb γ f) r
  rw [sub_self, IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh hγ0 f r] at hcm
  have hand : γ (Metric.closedBall (covarianceRKHSEmb γ f) r) ≤ γ (Metric.closedBall 0 r) :=
    IsGaussian.measure_closedBall_le_closedBall_zero hγ0 _ r
  rw [hcm] at hand
  have hcancel :
      ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖f‖ ^ 2)) *
          (ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) *
            ∫⁻ u in Metric.closedBall (0 : X) r,
              ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ) =
        ∫⁻ u in Metric.closedBall (0 : X) r,
          ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hexp0 : (1 / 2 : ℝ) * ‖f‖ ^ 2 + -‖f‖ ^ 2 / 2 = 0 := by ring
    rw [hexp0, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  calc ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ
      = ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖f‖ ^ 2)) *
          (ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) *
            ∫⁻ u in Metric.closedBall (0 : X) r,
              ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ) := hcancel.symm
    _ ≤ ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖f‖ ^ 2)) * γ (Metric.closedBall 0 r) :=
        mul_le_mul_of_nonneg_left hand bot_le

/-- Real Bochner integral lower bound `γ.real (B_r(0)) ≤ ∫_{B_r(0)} cosh(f) dγ`. -/
theorem IsGaussian.measureReal_closedBall_zero_le_setIntegral_cosh {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (r : ℝ) :
    γ.real (Metric.closedBall 0 r) ≤
      ∫ u in Metric.closedBall (0 : X) r, Real.cosh ((f : Lp ℝ 2 γ) u) ∂γ := by
  have hint_cosh : Integrable (fun u ↦ Real.cosh ((f : Lp ℝ 2 γ) u)) γ :=
    integrable_cosh_covarianceRKHS hγ0 f
  have hle := IsGaussian.measure_closedBall_zero_le_setLIntegral_cosh f r
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cosh.integrableOn
    (ae_of_all _ fun _ ↦ (Real.cosh_pos _).le)] at hle
  have hnn : 0 ≤ ∫ u in Metric.closedBall (0 : X) r, Real.cosh ((f : Lp ℝ 2 γ) u) ∂γ :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ (Real.cosh_pos _).le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hnn] at hto

/-- Real Bochner integral upper bound `∫_{B_r(0)} cosh(f) dγ ≤ exp(‖f‖^2 / 2) * γ.real (B_r(0))`. -/
theorem IsGaussian.setIntegral_cosh_closedBall_zero_le {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (r : ℝ) :
    ∫ u in Metric.closedBall (0 : X) r, Real.cosh ((f : Lp ℝ 2 γ) u) ∂γ ≤
      Real.exp ((1 / 2 : ℝ) * ‖f‖ ^ 2) * γ.real (Metric.closedBall 0 r) := by
  have hint_cosh : Integrable (fun u ↦ Real.cosh ((f : Lp ℝ 2 γ) u)) γ :=
    integrable_cosh_covarianceRKHS hγ0 f
  have hle := IsGaussian.setLIntegral_cosh_closedBall_zero_le hγ0 f r
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cosh.integrableOn
      (ae_of_all _ fun _ ↦ (Real.cosh_pos _).le),
    ← ENNReal.ofReal_toReal (measure_ne_top γ (Metric.closedBall 0 r)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)).mp hle

/-- Strict positivity of centered-shifted closed balls at every Cameron–Martin point. -/
theorem IsGaussian.measure_closedBall_covarianceRKHSEmb_pos {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) {r : ℝ} (hr : 0 < r) :
    0 < γ (Metric.closedBall (covarianceRKHSEmb γ f) r) := by
  have hcm := IsGaussian.measure_closedBall_eq_cameronMartin hγ0 f (covarianceRKHSEmb γ f) r
  rw [sub_self, IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh hγ0 f r] at hcm
  have hlow := IsGaussian.measure_closedBall_zero_le_setLIntegral_cosh f r
  have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpos2 : (0 : ℝ≥0∞) < γ (Metric.closedBall 0 r) :=
    IsGaussian.measure_closedBall_zero_pos hγ0 hr
  have hprod :
      (0 : ℝ≥0∞) <
        ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) * γ (Metric.closedBall 0 r) :=
    ENNReal.mul_pos hpos1.ne' hpos2.ne'
  rw [hcm]
  exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_left hlow bot_le)

/-- Every point `covarianceRKHSEmb γ f` belongs to the topological support of centered `γ`. -/
theorem IsGaussian.covarianceRKHSEmb_mem_support {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    covarianceRKHSEmb γ f ∈ γ.support :=
  (Metric.nhds_basis_closedBall.mem_measureSupport).mpr fun _ hr ↦
    IsGaussian.measure_closedBall_covarianceRKHSEmb_pos hγ0 f hr

/-- The Cameron–Martin subspace is contained in the topological support of centered `γ`. -/
theorem IsGaussian.cameronMartinSpace_subset_support {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) :
    (cameronMartinSpace γ : Set X) ⊆ γ.support := by
  intro x hx
  obtain ⟨f, rfl⟩ := (mem_cameronMartinSpace_iff γ x).mp hx
  exact IsGaussian.covarianceRKHSEmb_mem_support hγ0 f

end CoshUpper

/-! ### Section 2: Cameron–Martin Energy and the Gaussian Onsager–Machlup Theorem -/

section Energy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The Cameron–Martin Onsager–Machlup energy functional `(1 / 2) * ‖h‖_{E}^2` on
`cameronMartinSpace γ`, extended by `0` outside `cameronMartinSpace γ`. -/
noncomputable def cameronMartinEnergy (γ : Measure X) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ cameronMartinSpace γ then
    (1 / 2 : ℝ) * ‖(cameronMartinEquiv γ).symm ⟨x, hx⟩‖ ^ 2
  else 0

/-- Definitional unfolding of `cameronMartinEnergy`. -/
theorem cameronMartinEnergy_def (γ : Measure X) (x : X) :
    cameronMartinEnergy γ x = by
      classical
      exact if hx : x ∈ cameronMartinSpace γ then
        (1 / 2 : ℝ) * ‖(cameronMartinEquiv γ).symm ⟨x, hx⟩‖ ^ 2
      else 0 := by
  rfl

/-- At an embedded RKHS element `covarianceRKHSEmb γ f`, `cameronMartinEnergy γ` equals
`(1 / 2) * ‖f‖ ^ 2`. -/
@[simp]
theorem cameronMartinEnergy_covarianceRKHSEmb (γ : Measure X) (f : CovarianceRKHS γ) :
    cameronMartinEnergy γ (covarianceRKHSEmb γ f) = (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
  classical
  have hmem : covarianceRKHSEmb γ f ∈ cameronMartinSpace γ :=
    covarianceRKHSEmb_mem_cameronMartinSpace γ f
  rw [cameronMartinEnergy_def, dite_eq_left hmem, cameronMartinEquiv_symm_apply_emb]

/-- `cameronMartinEnergy γ` vanishes at `0`. -/
@[simp]
theorem cameronMartinEnergy_zero (γ : Measure X) : cameronMartinEnergy γ 0 = 0 := by
  have h0 := cameronMartinEnergy_covarianceRKHSEmb γ 0
  rwa [map_zero, norm_zero, zero_pow two_ne_zero, mul_zero] at h0

/-- `cameronMartinEnergy γ` is everywhere nonnegative. -/
theorem cameronMartinEnergy_nonneg (γ : Measure X) (x : X) :
    0 ≤ cameronMartinEnergy γ x := by
  classical
  rw [cameronMartinEnergy_def]
  split_ifs <;> positivity

end Energy

section Limit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private lemma eventually_closedBall_covarianceRKHSEmb_div_le
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0)
    (f : CovarianceRKHS γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      γ (Metric.closedBall (covarianceRKHSEmb γ f) r) / γ (Metric.closedBall 0 r) ≤
        ENNReal.ofReal (Real.exp ε) *
          ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) := by
  have hδpos : 0 < √(ε / 2) := Real.sqrt_pos.mpr (half_pos hε)
  obtain ⟨xStar, hxStar⟩ :=
    Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f) (√(ε / 2)) hδpos
  let g : CovarianceRKHS γ := toCovarianceRKHS γ xStar
  let d : CovarianceRKHS γ := f - g
  have hd_norm : ‖d‖ < √(ε / 2) := by
    simpa only [d, g, dist_eq_norm, norm_sub_rev] using hxStar
  have hd_energy : (1 / 2 : ℝ) * ‖d‖ ^ 2 ≤ ε / 2 := by
    have hsq : ‖d‖ ^ 2 ≤ (√(ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_norm.le 2
    rw [Real.sq_sqrt (half_pos hε).le] at hsq
    linarith
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hg_ae : (g : Lp ℝ 2 γ) =ᵐ[γ] fun u ↦ xStar u := by
    rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
    exact (xStar.comp_memLp' hν).coeFn_toLp
  have hf_eq : f = g + d := by simp [d]
  have hf_ae : (f : Lp ℝ 2 γ) =ᵐ[γ] fun u ↦ xStar u + (d : Lp ℝ 2 γ) u := by
    have hsum : ((g + d : CovarianceRKHS γ) : Lp ℝ 2 γ) =
        (g : Lp ℝ 2 γ) + (d : Lp ℝ 2 γ) := rfl
    filter_upwards [hg_ae, Lp.coeFn_add (g : Lp ℝ 2 γ) (d : Lp ℝ 2 γ)] with u hgu hadd
    calc (f : Lp ℝ 2 γ) u = ((g + d : CovarianceRKHS γ) : Lp ℝ 2 γ) u := by rw [← hf_eq]
      _ = (g : Lp ℝ 2 γ) u + (d : Lp ℝ 2 γ) u := by simpa only [hsum, Pi.add_apply] using hadd
      _ = xStar u + (d : Lp ℝ 2 γ) u := by rw [hgu]
  let r₀ : ℝ := ε / (2 * (‖xStar‖ + 1))
  have hr₀ : 0 < r₀ := div_pos hε (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_bd : ‖xStar‖ * r ≤ ε / 2 := by
    have h1 : r < ε / (2 * (‖xStar‖ + 1)) := hr.2
    have hmul : ‖xStar‖ * r ≤ (‖xStar‖ + 1) * (ε / (2 * (‖xStar‖ + 1))) :=
      mul_le_mul (by linarith [norm_nonneg xStar]) h1.le hr_pos.le (by positivity)
    have hden : 2 * (‖xStar‖ + 1) ≠ 0 := by positivity
    calc ‖xStar‖ * r ≤ (‖xStar‖ + 1) * (ε / (2 * (‖xStar‖ + 1))) := hmul
      _ = ε / 2 := by field_simp [hden]
  have hcosh_le :
      ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ ≤
        ENNReal.ofReal (Real.exp (ε / 2)) *
          ∫⁻ u in Metric.closedBall (0 : X) r,
            ENNReal.ofReal (Real.cosh ((d : Lp ℝ 2 γ) u)) ∂γ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_closedBall ?_
    filter_upwards [hf_ae] with u hfu hu
    rw [hfu]
    have hxu : |xStar u| ≤ ε / 2 := by
      have h1 : |xStar u| ≤ ‖xStar‖ * ‖u‖ := xStar.le_opNorm u
      have h2 : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans hr_bd)
    have hpt : Real.cosh (xStar u + (d : Lp ℝ 2 γ) u) ≤
        Real.exp (ε / 2) * Real.cosh ((d : Lp ℝ 2 γ) u) :=
      (cosh_add_le_exp_abs_mul_cosh (xStar u) ((d : Lp ℝ 2 γ) u)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxu) (Real.cosh_pos _).le)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hpt
  have hd_bd := IsGaussian.setLIntegral_cosh_closedBall_zero_le hγ0 d r
  have hcm := IsGaussian.measure_closedBall_eq_cameronMartin hγ0 f (covarianceRKHSEmb γ f) r
  rw [sub_self, IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh hγ0 f r] at hcm
  have hprod_le :
      ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ ≤
        ENNReal.ofReal (Real.exp ε) * γ (Metric.closedBall 0 r) := by
    calc ∫⁻ u in Metric.closedBall (0 : X) r, ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ
        ≤ ENNReal.ofReal (Real.exp (ε / 2)) *
            (ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖d‖ ^ 2)) *
              γ (Metric.closedBall 0 r)) :=
          hcosh_le.trans (mul_le_mul_of_nonneg_left hd_bd bot_le)
      _ = ENNReal.ofReal (Real.exp (ε / 2 + (1 / 2 : ℝ) * ‖d‖ ^ 2)) *
            γ (Metric.closedBall 0 r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp ε) * γ (Metric.closedBall 0 r) := by
          gcongr
          linarith
  have hnum_le :
      γ (Metric.closedBall (covarianceRKHSEmb γ f) r) ≤
        ENNReal.ofReal (Real.exp ε) *
          ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) *
          γ (Metric.closedBall 0 r) := by
    rw [hcm]
    have hcoeff : ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) =
        ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) := by
      congr 2
      ring
    rw [hcoeff]
    calc ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) *
            ∫⁻ u in Metric.closedBall (0 : X) r,
              ENNReal.ofReal (Real.cosh ((f : Lp ℝ 2 γ) u)) ∂γ
        ≤ ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) *
            (ENNReal.ofReal (Real.exp ε) * γ (Metric.closedBall 0 r)) :=
          mul_le_mul_of_nonneg_left hprod_le bot_le
      _ = ENNReal.ofReal (Real.exp ε) *
            ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))) *
            γ (Metric.closedBall 0 r) := by ac_rfl
  exact (ENNReal.div_le_iff_le_mul
    (Or.inl (IsGaussian.measure_closedBall_zero_pos hγ0 hr_pos).ne')
    (Or.inl (measure_ne_top γ _))).mpr hnum_le

/-- **Banach-space Gaussian Onsager–Machlup Limit Theorem (RKHS form)**: for any centered Gaussian
Borel probability measure `γ` on a second-countable real Banach space `X` and
`f : CovarianceRKHS γ`, `γ (B_r(covarianceRKHSEmb γ f)) / γ (B_r(0)) → exp (-‖f‖ ^ 2 / 2)` as
`r → 0+`. -/
theorem IsGaussian.tendsto_closedBall_covarianceRKHSEmb_div_closedBall_zero
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0)
    (f : CovarianceRKHS γ) :
    Filter.Tendsto
      (fun r : ℝ ↦ γ (Metric.closedBall (covarianceRKHSEmb γ f) r) / γ (Metric.closedBall 0 r))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2))))) := by
  let q : ℝ → ℝ≥0∞ := fun r ↦
    γ (Metric.closedBall (covarianceRKHSEmb γ f) r) / γ (Metric.closedBall 0 r)
  let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * ‖f‖ ^ 2)))
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), L ≤ q r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hcm := IsGaussian.measure_closedBall_eq_cameronMartin hγ0 f (covarianceRKHSEmb γ f) r
    rw [sub_self, IsGaussian.setLIntegral_ofReal_exp_neg_closedBall_zero_eq_cosh hγ0 f r] at hcm
    have hcosh := IsGaussian.measure_closedBall_zero_le_setLIntegral_cosh f r
    have hmul :
        L * γ (Metric.closedBall 0 r) ≤ γ (Metric.closedBall (covarianceRKHSEmb γ f) r) := by
      rw [hcm, show ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) = L by congr 2; ring]
      exact mul_le_mul_of_nonneg_left hcosh bot_le
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (IsGaussian.measure_closedBall_zero_pos hγ0 hr).ne')
      (Or.inl (measure_ne_top γ _))).mpr hmul
  have hinf : L ≤ Filter.liminf q (𝓝[>] (0 : ℝ)) :=
    Filter.le_liminf_of_le (by isBoundedDefault) hlow
  have hsup : Filter.limsup q (𝓝[>] (0 : ℝ)) ≤ L := by
    have hbd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        Filter.limsup q (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal (Real.exp ε) * L := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hev := eventually_closedBall_covarianceRKHSEmb_div_le hγ0 f hε
      exact (Filter.limsup_le_limsup hev).trans_eq (by dsimp only [L]; exact Filter.limsup_const _)
    have htend : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp ε) * L)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have hc : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp ε))
            (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp 0))) :=
          ENNReal.tendsto_ofReal Real.continuous_exp.continuousAt
        simpa using h0.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const hc (Or.inl one_ne_zero)
    exact ge_of_tendsto htend hbd
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

/-- **Banach-space Gaussian Onsager–Machlup Limit Theorem (origin denominator)**: for any
`h ∈ cameronMartinSpace γ`, `γ (B_r(h)) / γ (B_r(0)) → exp (-cameronMartinEnergy γ h)` as
`r → 0+`. -/
theorem IsGaussian.tendsto_closedBall_div_closedBall_zero_of_mem_cameronMartinSpace
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) {h : X} (hh : h ∈ cameronMartinSpace γ) :
    Filter.Tendsto (fun r : ℝ ↦ γ (Metric.closedBall h r) / γ (Metric.closedBall 0 r))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp (-cameronMartinEnergy γ h)))) := by
  obtain ⟨f, rfl⟩ := (mem_cameronMartinSpace_iff γ h).mp hh
  simpa [cameronMartinEnergy_covarianceRKHSEmb] using
    IsGaussian.tendsto_closedBall_covarianceRKHSEmb_div_closedBall_zero hγ0 f

/-- **Banach-space Gaussian Onsager–Machlup Limit Theorem (pair form)**: for all
`h₁, h₂ ∈ cameronMartinSpace γ`,
`γ (B_r(h₁)) / γ (B_r(h₂)) → exp (cameronMartinEnergy γ h₂ - cameronMartinEnergy γ h₁)` as
`r → 0+`. -/
theorem IsGaussian.tendsto_closedBall_div_closedBall_of_mem_cameronMartinSpace
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) {h₁ h₂ : X}
    (hh₁ : h₁ ∈ cameronMartinSpace γ) (hh₂ : h₂ ∈ cameronMartinSpace γ) :
    Filter.Tendsto (fun r : ℝ ↦ γ (Metric.closedBall h₁ r) / γ (Metric.closedBall h₂ r))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (Real.exp (cameronMartinEnergy γ h₂ - cameronMartinEnergy γ h₁)))) := by
  have ht₁ :=
    IsGaussian.tendsto_closedBall_div_closedBall_zero_of_mem_cameronMartinSpace hγ0 hh₁
  have ht₂ :=
    IsGaussian.tendsto_closedBall_div_closedBall_zero_of_mem_cameronMartinSpace hγ0 hh₂
  let L₁ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-cameronMartinEnergy γ h₁))
  let L₂ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-cameronMartinEnergy γ h₂))
  have hL₂_pos : L₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hdiv :
      Filter.Tendsto
        (fun r : ℝ ↦
          (γ (Metric.closedBall h₁ r) / γ (Metric.closedBall 0 r)) /
            (γ (Metric.closedBall h₂ r) / γ (Metric.closedBall 0 r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (L₁ / L₂)) :=
    ENNReal.Tendsto.div ht₁ (Or.inr hL₂_pos) ht₂ (Or.inl ENNReal.ofReal_ne_top)
  have hL_eq : L₁ / L₂ =
      ENNReal.ofReal (Real.exp (cameronMartinEnergy γ h₂ - cameronMartinEnergy γ h₁)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2
    ring
  rw [hL_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h0pos : γ (Metric.closedBall (0 : X) r) ≠ 0 :=
    (IsGaussian.measure_closedBall_zero_pos hγ0 hr).ne'
  have h0top : γ (Metric.closedBall (0 : X) r) ≠ ⊤ := measure_ne_top γ _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr h0pos)) (Or.inl (measure_ne_top γ _)), inv_inv,
    mul_assoc, mul_left_comm (γ (Metric.closedBall (0 : X) r))⁻¹ _ _,
    ENNReal.inv_mul_cancel h0pos h0top, mul_one, ← div_eq_mul_inv]

end Limit

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity witness on `ℝ` for `gaussianReal 0 1`: the Cameron–Martin space is all of `ℝ`,
`cameronMartinEnergy (gaussianReal 0 1) h = (1 / 2 : ℝ) * h ^ 2`, and
`gaussianReal 0 1 (B_r(h)) / gaussianReal 0 1 (B_r(0)) → exp (-(1 / 2) * h ^ 2)`. -/
theorem banach_om_gaussianReal_witness (h : ℝ) :
    h ∈ cameronMartinSpace (gaussianReal 0 1) ∧
      cameronMartinEnergy (gaussianReal 0 1) h = (1 / 2 : ℝ) * h ^ 2 ∧
      Filter.Tendsto
        (fun r : ℝ ↦ gaussianReal 0 1 (Metric.closedBall h r) /
          gaussianReal 0 1 (Metric.closedBall 0 r))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * h ^ 2))))) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let f : CovarianceRKHS γ := toCovarianceRKHS γ (h • ContinuousLinearMap.id ℝ ℝ)
  have hγ0 : ∫ x : ℝ, x ∂γ = 0 := by simp [γ, integral_id_gaussianReal]
  have hf_emb : covarianceRKHSEmb γ f = h := by
    dsimp only [f]
    rw [covarianceRKHSEmb_toCovarianceRKHS, map_smul, uncenteredCovarianceOp_gaussianReal_std,
      smul_eq_mul, mul_one]
  have hf_norm : ‖f‖ ^ 2 = h ^ 2 := by
    have hν : MemLp id 2 γ := IsGaussian.memLp_two_id
    dsimp only [f]
    rw [norm_sq_toCovarianceRKHS hν]
    have hsq : ∫ x : ℝ, (h * x) ^ 2 ∂γ = h ^ 2 * ∫ x : ℝ, x ^ 2 ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hx2 : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
      have hvar : Var[id; γ] = 1 := by simp [γ, variance_id_gaussianReal]
      rw [variance_eq_integral aemeasurable_id] at hvar
      simpa [γ, hγ0] using hvar
    calc ∫ x : ℝ, (h • ContinuousLinearMap.id ℝ ℝ) x ^ 2 ∂γ
        = ∫ x : ℝ, (h * x) ^ 2 ∂γ := by simp
      _ = h ^ 2 * ∫ x : ℝ, x ^ 2 ∂γ := hsq
      _ = h ^ 2 := by rw [hx2, mul_one]
  have hh_mem : h ∈ cameronMartinSpace γ := by
    rw [← hf_emb]
    exact covarianceRKHSEmb_mem_cameronMartinSpace γ f
  have hh_energy : cameronMartinEnergy γ h = (1 / 2 : ℝ) * h ^ 2 := by
    calc cameronMartinEnergy γ h
        = cameronMartinEnergy γ (covarianceRKHSEmb γ f) := by rw [hf_emb]
      _ = (1 / 2 : ℝ) * ‖f‖ ^ 2 := cameronMartinEnergy_covarianceRKHSEmb γ f
      _ = (1 / 2 : ℝ) * h ^ 2 := by rw [hf_norm]
  refine ⟨hh_mem, hh_energy, ?_⟩
  rw [← hh_energy]
  exact IsGaussian.tendsto_closedBall_div_closedBall_zero_of_mem_cameronMartinSpace hγ0 hh_mem

/-- Degenerate Gaussian witness on `ℝ`: for `Measure.dirac (0 : ℝ)`, `1` lies outside
`cameronMartinSpace` and outside `.support`, so the Onsager–Machlup ratio vanishes rather than
matching `exp (-cameronMartinEnergy)`. -/
theorem banach_om_dirac_zero_witness :
    (1 : ℝ) ∉ cameronMartinSpace (Measure.dirac (0 : ℝ)) ∧
      (1 : ℝ) ∉ (Measure.dirac (0 : ℝ)).support := by
  have hmem : (1 : ℝ) ∉ cameronMartinSpace (Measure.dirac (0 : ℝ)) := by
    intro h
    obtain ⟨f, hf⟩ := (mem_cameronMartinSpace_iff (Measure.dirac (0 : ℝ)) 1).mp h
    have h0 : f = 0 := Subtype.ext
      ((Submodule.eq_bot_iff _).mp covarianceRKHS_dirac_zero f.1 f.2)
    rw [h0, map_zero] at hf
    exact one_ne_zero hf.symm
  have hsupp : (1 : ℝ) ∉ (Measure.dirac (0 : ℝ)).support := by
    intro h
    have hpos : (0 : ℝ≥0∞) < Measure.dirac (0 : ℝ) (Metric.ball 1 (1 / 2)) :=
      (Metric.nhds_basis_ball.mem_measureSupport).mp h (1 / 2) (by norm_num)
    have hnot : (0 : ℝ) ∉ Metric.ball (1 : ℝ) (1 / 2) := by
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num
    have h0 : Measure.dirac (0 : ℝ) (Metric.ball 1 (1 / 2)) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_notMem hnot]
    exact hpos.ne' h0
  exact ⟨hmem, hsupp⟩

end Witnesses

end ProbabilityTheory
