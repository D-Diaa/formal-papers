/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Analysis.Variational.VariationalGMT.WassersteinGradientFlows
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.MehlerSemigroup
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.InformationTheory.KullbackLeibler.Talagrand
import PaperLib.MeasureTheory.OptimalTransport.BenamouBrenier
import PaperLib.MeasureTheory.OptimalTransport.FirstOrderExpansion
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Smoothed-Measure Transport Perturbation along the Ornstein--Uhlenbeck Flow

This module develops quantitative quadratic Wasserstein (`W₂`) contraction, smoothing perturbation,
continuity-equation, Benamou--Brenier action, and relative-entropy bounds along the forward
Ornstein--Uhlenbeck (OU) measure flow `ouFlowLaw P t = ouLaw P (ouSigma t)` on a finite-dimensional
real inner product space `E`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.ouFlowLaw`: the time-parametrized forward Ornstein--Uhlenbeck measure
  flow `P ↦ ouLaw P (ouSigma t)`.
- `PaperLib.ProbabilityTheory.ouFlowVelocity`: the OU probability-flow velocity field
  `v_t(u) = -(u + ouScore P (ouSigma t) u)`.

## Main results

- `PaperLib.ProbabilityTheory.ouFlowLaw_zero`,
  `PaperLib.ProbabilityTheory.ouFlowLaw_stdGaussian`,
  `PaperLib.ProbabilityTheory.ouFlowLaw_add`: initial value, Gaussian invariance, and semigroup
  composition of `ouFlowLaw`.
- `PaperLib.ProbabilityTheory.wassersteinEDist_two_ouFlowLaw_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_ouFlowLaw_stdGaussian_le`: synchronous-coupling
  exponential `W₂` contraction `W₂(P_t, Q_t) ≤ e^{-t} W₂(P, Q)`.
- `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_self_ouFlowLaw_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_self_ouFlowLaw_le_of_isotropic`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_ouFlowLaw_sub_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_le_ouFlowLaw_add`: quantitative smoothing
  perturbation bounds between `P`, `P_s`, and `P_t`, and the smoothed triangle inequality.
- `PaperLib.ProbabilityTheory.integral_norm_sq_ouFlowVelocity_le`: Tweedie--Jensen `L²(P_t)` score
  velocity bound.
- `PaperLib.ProbabilityTheory.isContinuityEquation_ouFlowLaw`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_ouFlowLaw_le_benamouBrenierAction`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_ouFlowLaw_le_integral_eLpNorm`: the OU
  Fokker--Planck continuity equation and resulting Benamou--Brenier and reparametrized `L²`-speed
  `W₂` estimates.
- `PaperLib.ProbabilityTheory.klDiv_ouFlowLaw_stdGaussian_le`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_ouFlowLaw_stdGaussian_le_klDiv`: finite-KL
  upper bound and Talagrand / Otto--Villani quadratic transportation--entropy bound along the OU
  flow.

## References

* J.-D. Benamou and Y. Brenier, *A computational fluid mechanics solution to the Monge--Kantorovich
  mass transfer problem*, Numer. Math. **84** (2000), 375--393, DOI:10.1007/s002110050002.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2005, DOI:10.1007/978-3-7643-8722-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, 2009, DOI:10.1007/978-3-540-71050-9.
* F. Otto and C. Villani, *Generalization of an inequality by Talagrand and links with the
  logarithmic Sobolev inequality*, J. Funct. Anal. **173** (2000), 361--400,
  DOI:10.1006/jfan.1999.3557.
* D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de Probabilités XIX, Lecture
  Notes in Mathematics **1123**, Springer, 1985, DOI:10.1007/bfb0075847.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs **62**, American
  Mathematical Society, 1998, DOI:10.1090/surv/062.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Ornstein--Uhlenbeck measure flow and score velocity -/

section OUFlowDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Time-parametrized forward Ornstein--Uhlenbeck measure flow `P ↦ ouLaw P (ouSigma t)`. -/
def ouFlowLaw (P : Measure E) (t : ℝ) : Measure E :=
  ouLaw P (ouSigma t)

/-- Defining formula for `PaperLib.ProbabilityTheory.ouFlowLaw`. -/
theorem ouFlowLaw_def (P : Measure E) (t : ℝ) :
    ouFlowLaw P t = ouLaw P (ouSigma t) := by rfl

/-- `PaperLib.ProbabilityTheory.ouFlowLaw P t` is a probability measure whenever `P` is a
probability measure. -/
instance isProbabilityMeasure_ouFlowLaw (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (ouFlowLaw P t) := by
  rw [ouFlowLaw_def]
  infer_instance

/-- At `t = 0`, `PaperLib.ProbabilityTheory.ouFlowLaw P 0` recovers `P`. -/
@[simp]
theorem ouFlowLaw_zero (P : Measure E) : ouFlowLaw P 0 = P := by
  rw [ouFlowLaw_def, ouSigma_zero, ouLaw_zero]

/-- Fixed-point invariance of `stdGaussian E` under `PaperLib.ProbabilityTheory.ouFlowLaw`. -/
theorem ouFlowLaw_stdGaussian [BorelSpace E] (t : ℝ) :
    ouFlowLaw (stdGaussian E) t = stdGaussian E := by
  rw [ouFlowLaw_def, ouLaw_stdGaussian (ouSigma_nonneg t) (ouSigma_le_one t)]

/-- Semigroup composition law `ouFlowLaw (ouFlowLaw P s) t = ouFlowLaw P (s + t)` for `s, t ≥ 0`.
-/
theorem ouFlowLaw_add [BorelSpace E] (P : Measure E) [IsFiniteMeasure P] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouFlowLaw (ouFlowLaw P s) t = ouFlowLaw P (s + t) := by
  rw [ouFlowLaw_def, ouFlowLaw_def, ouFlowLaw_def,
    ouLaw_ouLaw P (ouSigma_nonneg s) (ouSigma_le_one s) (ouSigma_nonneg t) (ouSigma_le_one t),
    ouSigma_add_sq hs ht, Real.sqrt_sq (ouSigma_nonneg (s + t))]

/-- Probability-flow velocity field `v_t(u) = -(u + ouScore P (ouSigma t) u)` driving the
Ornstein--Uhlenbeck Fokker--Planck continuity equation. -/
def ouFlowVelocity (P : Measure E) (t : ℝ) (u : E) : E :=
  -(u + ouScore P (ouSigma t) u)

/-- Defining formula for `PaperLib.ProbabilityTheory.ouFlowVelocity`. -/
theorem ouFlowVelocity_def (P : Measure E) (t : ℝ) (u : E) :
    ouFlowVelocity P t u = -(u + ouScore P (ouSigma t) u) := by rfl

end OUFlowDefs

/-! ### Private Gaussian moment and synchronous-coupling helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ouPerturb_ouSigma_apply {t : ℝ} (ht : 0 ≤ t) (x z : E) :
    ouPerturb (ouSigma t) (x, z) = Real.exp (-t) • x + ouSigma t • z := by
  rw [ouPerturb_def, sqrt_one_sub_ouSigma_sq ht]

private lemma ouSigma_sq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ouSigma t ^ 2 = 1 - Real.exp (-2 * t) := by
  rw [ouSigma_def, Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))]

private lemma hasDerivAt_ouSigma_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt ouSigma (Real.exp (-2 * t) / ouSigma t) t := by
  have hpos : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert (hasDerivAt_const t (1 : ℝ)).sub (hmul.exp) using 1
    ring
  have hfun : ouSigma = fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s)) := funext ouSigma_def
  rw [hfun]
  convert h1.sqrt hpos.ne' using 1
  dsimp only
  ring

private lemma integrable_id_stdGaussian :
    Integrable (fun z : E ↦ z) (stdGaussian E) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hm : Measurable (fun x : Fin d → ℝ ↦ ∑ i, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integrable_map_measure (by fun_prop) hm.aemeasurable]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i) h1).smul_const (b i)

private lemma integral_id_stdGaussian :
    ∫ z : E, z ∂stdGaussian E = 0 := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm : Measurable (fun x : Fin d → ℝ ↦ ∑ i, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map hm.aemeasurable (by fun_prop)]
  have hint : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i • b i) μ := fun i ↦ by
    have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i) h1).smul_const
      (b i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_smul_const]
  have h0 : ∫ x : Fin d → ℝ, x i ∂μ = 0 := by
    dsimp only [μ]
    have heval := integral_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i)
      (f := fun t : ℝ ↦ t) (by fun_prop)
    rw [heval]
    exact integral_id_gaussianReal
  rw [h0, zero_smul]

private lemma integrable_norm_sq_stdGaussian :
    Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hm : Measurable (fun x : Fin d → ℝ ↦ ∑ i, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integrable_map_measure (by fun_prop) hm.aemeasurable]
  have hnorm2 : (fun x : Fin d → ℝ ↦ ‖∑ i, x i • b i‖ ^ 2) = fun x ↦ ∑ i : Fin d, x i ^ 2 := by
    ext x
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum (fun i ↦ x i) (fun i ↦ x i)
      Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conj_trivial, ← sq]
  rw [Function.comp_def, hnorm2]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have h1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i) h1

private lemma integral_norm_sq_stdGaussian :
    ∫ z : E, ‖z‖ ^ 2 ∂stdGaussian E = (Module.finrank ℝ E : ℝ) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm : Measurable (fun x : Fin d → ℝ ↦ ∑ i, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map hm.aemeasurable (by fun_prop)]
  have hnorm2 : (fun x : Fin d → ℝ ↦ ‖∑ i, x i • b i‖ ^ 2) = fun x ↦ ∑ i : Fin d, x i ^ 2 := by
    ext x
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum (fun i ↦ x i) (fun i ↦ x i)
      Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conj_trivial, ← sq]
  have hint : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i ^ 2) μ := fun i ↦
    integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i)
      (memLp_id_gaussianReal 2).integrable_sq
  rw [hnorm2, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂μ = 1 := fun i ↦ by
    dsimp only [μ]
    have heval := integral_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i)
      (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    rw [heval]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  simp [hterm, d]

private lemma integrable_norm_of_integrable_norm_sq {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    Integrable (fun x : E ↦ ‖x‖) P := by
  refine ((integrable_const (1 : ℝ)).add hP2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma integrable_norm_sq_add_smul_prod_stdGaussian (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (a b : ℝ) :
    Integrable (fun p : E × E ↦ ‖a • p.1 + b • p.2‖ ^ 2) (P.prod (stdGaussian E)) := by
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) (P.prod (stdGaussian E)) :=
    hP2.comp_fst (stdGaussian E)
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (P.prod (stdGaussian E)) :=
    (integrable_norm_sq_stdGaussian (E := E)).comp_snd P
  refine (((h1.const_mul (2 * a ^ 2)).add (h2.const_mul (2 * b ^ 2)))).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  have htri : ‖a • p.1 + b • p.2‖ ≤ |a| * ‖p.1‖ + |b| * ‖p.2‖ := by
    calc ‖a • p.1 + b • p.2‖
        ≤ ‖a • p.1‖ + ‖b • p.2‖ := norm_add_le _ _
      _ = |a| * ‖p.1‖ + |b| * ‖p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq : ‖a • p.1 + b • p.2‖ ^ 2 ≤ (|a| * ‖p.1‖ + |b| * ‖p.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (|a| * ‖p.1‖ - |b| * ‖p.2‖), sq_abs a, sq_abs b]

private lemma integral_norm_sq_add_smul_prod_stdGaussian (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (a b : ℝ) :
    ∫ p : E × E, ‖a • p.1 + b • p.2‖ ^ 2 ∂(P.prod (stdGaussian E)) =
      a ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P + (Module.finrank ℝ E : ℝ) * b ^ 2 := by
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) (P.prod (stdGaussian E)) :=
    hP2.comp_fst (stdGaussian E)
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (P.prod (stdGaussian E)) :=
    (integrable_norm_sq_stdGaussian (E := E)).comp_snd P
  have hcross : Integrable (fun p : E × E ↦ inner ℝ p.1 p.2) (P.prod (stdGaussian E)) := by
    refine ((h1.add h2).div_const 2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hcs : |inner ℝ p.1 p.2| ≤ ‖p.1‖ * ‖p.2‖ := abs_real_inner_le_norm p.1 p.2
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have hexp : (fun p : E × E ↦ ‖a • p.1 + b • p.2‖ ^ 2) =
      fun p ↦ (a ^ 2 * ‖p.1‖ ^ 2 + (2 * a * b) * inner ℝ p.1 p.2) + b ^ 2 * ‖p.2‖ ^ 2 := by
    ext p
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  rw [hexp, integral_add (f := fun p : E × E ↦ a ^ 2 * ‖p.1‖ ^ 2 + (2 * a * b) * inner ℝ p.1 p.2)
      (g := fun p : E × E ↦ b ^ 2 * ‖p.2‖ ^ 2)
      ((h1.const_mul _).add (hcross.const_mul _)) (h2.const_mul _),
    integral_add (f := fun p : E × E ↦ a ^ 2 * ‖p.1‖ ^ 2)
      (g := fun p : E × E ↦ (2 * a * b) * inner ℝ p.1 p.2)
      (h1.const_mul _) (hcross.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hf1 : ∫ p : E × E, ‖p.1‖ ^ 2 ∂(P.prod (stdGaussian E)) = ∫ x, ‖x‖ ^ 2 ∂P := by
    rw [integral_prod _ h1]
    simp [integral_const, probReal_univ]
  have hf2 : ∫ p : E × E, ‖p.2‖ ^ 2 ∂(P.prod (stdGaussian E)) = (Module.finrank ℝ E : ℝ) := by
    rw [integral_prod _ h2]
    simp [integral_norm_sq_stdGaussian, integral_const, probReal_univ]
  have hfc : ∫ p : E × E, inner ℝ p.1 p.2 ∂(P.prod (stdGaussian E)) = 0 := by
    rw [integral_prod _ hcross]
    have hinner : ∀ x : E, ∫ z : E, inner ℝ x z ∂stdGaussian E = 0 := fun x ↦ by
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ x)
        (integrable_id_stdGaussian (E := E))
      simpa [integral_id_stdGaussian] using hcomm
    simp [hinner]
  rw [hf1, hf2, hfc]
  ring

private lemma integrable_norm_sq_ouFlowLaw (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (t : ℝ) :
    Integrable (fun u : E ↦ ‖u‖ ^ 2) (ouFlowLaw P t) := by
  rw [ouFlowLaw_def, ouLaw_def,
    integrable_map_measure (by fun_prop) (measurable_ouPerturb _).aemeasurable]
  by_cases ht : 0 ≤ t
  · simpa only [Function.comp_def, ouPerturb_ouSigma_apply ht] using
      integrable_norm_sq_add_smul_prod_stdGaussian P hP2 (Real.exp (-t)) (ouSigma t)
  · have hσ : ouSigma t = 0 := by
      rw [ouSigma_def]
      refine Real.sqrt_eq_zero_of_nonpos ?_
      have h1 : (1 : ℝ) ≤ Real.exp (-2 * t) := Real.one_le_exp (by linarith)
      linarith
    simpa only [Function.comp_def, hσ, ouPerturb_zero] using hP2.comp_fst (stdGaussian E)

private lemma integral_norm_sq_ouFlowLaw (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : E, ‖u‖ ^ 2 ∂ouFlowLaw P t =
      Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P + (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-2 * t)) := by
  rw [ouFlowLaw_def, ouLaw_def, integral_map (measurable_ouPerturb _).aemeasurable (by fun_prop)]
  simp_rw [ouPerturb_ouSigma_apply ht]
  rw [integral_norm_sq_add_smul_prod_stdGaussian P hP2 (Real.exp (-t)) (ouSigma t)]
  have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp, ouSigma_sq_of_nonneg ht]

private def ouFlowProb (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    ProbabilityMeasure E :=
  ⟨ouFlowLaw P t, inferInstance⟩

private lemma hasFiniteMoment_two_ouFlowProb (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (t : ℝ) :
    TauCeti.HasFiniteMoment 2 (ouFlowProb P t : Measure E) := by
  change TauCeti.HasFiniteMoment 2 (ouFlowLaw P t)
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y) (ouFlowLaw P t) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  change eLpNorm (fun y : E ↦ edist (0 : E) y) 2 (ouFlowLaw P t) < ⊤
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas]
  simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
  have hlt : ∫⁻ y : E, ‖edist (0 : E) y‖ₑ ^ (2 : ℝ) ∂ouFlowLaw P t < ⊤ := by
    have hpt : ∀ y : E, ‖edist (0 : E) y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖y‖ ^ 2) := fun y ↦ by
      rw [edist_zero_left, eNorm_eq_self, ENNReal.rpow_two, ← ENNReal.coe_pow,
        ← ENNReal.ofReal_coe_nnreal]
      simp
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_ouFlowLaw P hP2 t)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

private lemma continuous_ouFlowProb (P : Measure E) [IsProbabilityMeasure P] :
    Continuous (ouFlowProb P) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hmap : ∀ t : ℝ,
      ∫ u, f u ∂(ouFlowProb P t : Measure E) =
        ∫ p : E × E, f (ouPerturb (ouSigma t) p) ∂(P.prod (stdGaussian E)) :=
    fun t ↦ by
      change ∫ u, f u ∂ouFlowLaw P t = _
      rw [ouFlowLaw_def, ouLaw_def]
      exact integral_map (measurable_ouPerturb _).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun t ↦ (f.continuous.measurable.comp (measurable_ouPerturb _)).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun p ↦ f.norm_coe_le_norm _)
    (integrable_const ‖f‖)
    (ae_of_all _ fun p ↦ by
      refine f.continuous.comp ?_
      simp_rw [ouPerturb_def]
      fun_prop)

end Helpers

/-! ### Synchronous contraction and smoothed-measure transport perturbation -/

section CouplingPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ornstein--Uhlenbeck Wasserstein contraction**: for all Borel probability measures `P, Q` on
`E` and `0 ≤ t`, `W₂(ouFlowLaw P t, ouFlowLaw Q t) ≤ exp (-t) * W₂(P, Q)`. -/
theorem wassersteinEDist_two_ouFlowLaw_le (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (ouFlowLaw Q t) ≤
      ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 P Q := by
  obtain ⟨γ, hγ, hγ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top P Q ⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩
  have hγ_prob : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let Φ : (E × E) × E → E × E :=
    fun p ↦ (ouPerturb (ouSigma t) (p.1.1, p.2), ouPerturb (ouSigma t) (p.1.2, p.2))
  have hΦ_meas : Measurable Φ := by
    refine ((measurable_ouPerturb (ouSigma t)).comp
      (measurable_fst.fst.prodMk measurable_snd)).prodMk
      ((measurable_ouPerturb (ouSigma t)).comp (measurable_fst.snd.prodMk measurable_snd))
  let γ' : Measure (E × E) := (γ.prod (stdGaussian E)).map Φ
  have hγ'_coup : TauCeti.IsCoupling γ' (ouFlowLaw P t) (ouFlowLaw Q t) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΦ_meas]
      have hcomp : Prod.fst ∘ Φ =
          ouPerturb (ouSigma t) ∘ Prod.map Prod.fst id := by ext p; rfl
      rw [hcomp, ← Measure.map_map (measurable_ouPerturb _) (measurable_fst.prodMap measurable_id),
        ← Measure.map_prod_map γ (stdGaussian E) measurable_fst measurable_id,
        ← Measure.fst, hγ.fst_eq, Measure.map_id, ouFlowLaw_def, ouLaw_def]
    · rw [Measure.snd, Measure.map_map measurable_snd hΦ_meas]
      have hcomp : Prod.snd ∘ Φ =
          ouPerturb (ouSigma t) ∘ Prod.map Prod.snd id := by ext p; rfl
      rw [hcomp, ← Measure.map_map (measurable_ouPerturb _) (measurable_snd.prodMap measurable_id),
        ← Measure.map_prod_map γ (stdGaussian E) measurable_snd measurable_id,
        ← Measure.snd, hγ.snd_eq, Measure.map_id, ouFlowLaw_def, ouLaw_def]
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 :=
    (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).measurable
  have hsq : TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (ouFlowLaw Q t) ^ (2 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 P Q) ^ (2 : ℝ) := by
    have hbound := TauCeti.wassersteinEDist_rpow_le_lintegral hd (p := 2) (by norm_num)
      ENNReal.ofNat_ne_top hγ'_coup
    simp only [ENNReal.toReal_ofNat] at hbound
    refine hbound.trans ?_
    have hed_meas : Measurable fun q : E × E ↦ edist q.1 q.2 ^ (2 : ℝ) := hd.pow_const _
    rw [lintegral_map hed_meas hΦ_meas]
    have hpt : ∀ p : (E × E) × E,
        edist (Φ p).1 (Φ p).2 ^ (2 : ℝ) =
          ENNReal.ofReal (Real.exp (-t)) ^ (2 : ℝ) * edist p.1.1 p.1.2 ^ (2 : ℝ) := fun p ↦ by
      dsimp only [Φ]
      rw [ouPerturb_ouSigma_apply ht, ouPerturb_ouSigma_apply ht, eDist_eq_eNorm_sub,
        eDist_eq_eNorm_sub]
      have hdiff : (Real.exp (-t) • p.1.1 + ouSigma t • p.2) -
          (Real.exp (-t) • p.1.2 + ouSigma t • p.2) = Real.exp (-t) • (p.1.1 - p.1.2) := by
        rw [smul_sub]; abel
      rw [hdiff, eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_pos (-t)).le,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp_rw [hpt]
    have hfst_meas : Measurable fun p : (E × E) × E ↦ edist p.1.1 p.1.2 ^ (2 : ℝ) :=
      (hd.comp measurable_fst).pow_const _
    rw [lintegral_const_mul _ hfst_meas, lintegral_prod _ hfst_meas.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hγ_sq : ∫⁻ q : E × E, edist q.1 q.2 ^ (2 : ℝ) ∂γ =
        TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
      have hmeas_ed : AEStronglyMeasurable (fun q : E × E ↦ edist q.1 q.2) γ :=
        (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
      rw [← hγ_opt, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas_ed]
      simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      simp
    rw [hγ_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hhalf := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    using hhalf

/-- **Contraction toward the standard Gaussian**: for every Borel probability measure `P` on `E`
and `0 ≤ t`, `W₂(ouFlowLaw P t, stdGaussian E) ≤ exp (-t) * W₂(P, stdGaussian E)`. -/
theorem wassersteinEDist_two_ouFlowLaw_stdGaussian_le (P : Measure E) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (stdGaussian E) ≤
      ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 P (stdGaussian E) := by
  simpa only [ouFlowLaw_stdGaussian] using wassersteinEDist_two_ouFlowLaw_le P (stdGaussian E) ht

/-- **Two-time Ornstein--Uhlenbeck transport perturbation**: for `0 ≤ s`, `0 ≤ t`, and a Borel
probability measure `P` with finite second moment,
`W₂(P_s, P_t)² ≤ (exp (-s) - exp (-t))² ∫ ‖x‖² dP + d (σ(s) - σ(t))²`. -/
theorem wassersteinEDist_two_sq_ouFlowLaw_sub_le (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw P s) (ouFlowLaw P t) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((Real.exp (-s) - Real.exp (-t)) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) * (ouSigma s - ouSigma t) ^ 2) := by
  let Ψ : E × E → E × E := fun p ↦ (ouPerturb (ouSigma s) p, ouPerturb (ouSigma t) p)
  have hΨ_meas : Measurable Ψ := (measurable_ouPerturb _).prodMk (measurable_ouPerturb _)
  let γ : Measure (E × E) := (P.prod (stdGaussian E)).map Ψ
  have hγ_coup : TauCeti.IsCoupling γ (ouFlowLaw P s) (ouFlowLaw P t) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΨ_meas, ouFlowLaw_def, ouLaw_def]; rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hΨ_meas, ouFlowLaw_def, ouLaw_def]; rfl
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 :=
    (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).measurable
  have hbound := TauCeti.wassersteinEDist_rpow_le_lintegral hd (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top hγ_coup
  simp only [ENNReal.toReal_ofNat] at hbound
  refine hbound.trans ?_
  have hed_meas : Measurable fun q : E × E ↦ edist q.1 q.2 ^ (2 : ℝ) := hd.pow_const _
  rw [lintegral_map hed_meas hΨ_meas]
  have hpt : ∀ p : E × E, edist (Ψ p).1 (Ψ p).2 ^ (2 : ℝ) =
      ENNReal.ofReal (‖(Real.exp (-s) - Real.exp (-t)) • p.1 +
        (ouSigma s - ouSigma t) • p.2‖ ^ 2) := fun p ↦ by
    dsimp only [Ψ]
    rw [ouPerturb_ouSigma_apply hs, ouPerturb_ouSigma_apply ht, eDist_eq_eNorm_sub,
      ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 2
    rw [sub_smul, sub_smul]
    abel
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_sq_add_smul_prod_stdGaussian P hP2 (Real.exp (-s) - Real.exp (-t))
      (ouSigma s - ouSigma t))
    (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_norm_sq_add_smul_prod_stdGaussian P hP2]

/-- **Self-smoothing transport perturbation**: for `0 ≤ t` and a Borel probability measure `P` with
finite second moment,
`W₂(P, P_t)² ≤ (1 - exp (-t))² ∫ ‖x‖² dP + d (1 - exp (-2 t))`. -/
theorem wassersteinEDist_two_sq_self_ouFlowLaw_le (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((1 - Real.exp (-t)) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-2 * t))) := by
  have h := wassersteinEDist_two_sq_ouFlowLaw_sub_le P hP2 le_rfl ht
  rw [ouFlowLaw_zero, neg_zero, Real.exp_zero, ouSigma_zero, zero_sub, neg_sq] at h
  rwa [ouSigma_sq_of_nonneg ht] at h

/-- **Isotropic self-smoothing transport perturbation**: if `∫ ‖x‖² dP = finrank ℝ E`, then
`W₂(P, P_t)² ≤ 2 d (1 - exp (-t))` for all `0 ≤ t`. -/
theorem wassersteinEDist_two_sq_self_ouFlowLaw_le_of_isotropic (P : Measure E)
    [IsProbabilityMeasure P] (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P)
    (hiso : ∫ x, ‖x‖ ^ 2 ∂P = (Module.finrank ℝ E : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-t))) := by
  have h := wassersteinEDist_two_sq_self_ouFlowLaw_le P hP2 ht
  rw [hiso] at h
  have hexp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have halg : (1 - Real.exp (-t)) ^ 2 * (Module.finrank ℝ E : ℝ) +
      (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-2 * t)) =
      2 * (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-t)) := by
    rw [hexp]; ring
  rwa [halg] at h

/-- **Smoothed triangle perturbation**: for all Borel probability measures `P, Q` on `E` and any
`t : ℝ`, `W₂(P, Q) ≤ W₂(P_t, Q_t) + W₂(P, P_t) + W₂(Q, Q_t)`. -/
theorem wassersteinEDist_two_le_ouFlowLaw_add (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    TauCeti.wassersteinEDist 2 P Q ≤
      TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (ouFlowLaw Q t) +
        TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) +
        TauCeti.wassersteinEDist 2 Q (ouFlowLaw Q t) := by
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 :=
    (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).measurable
  calc TauCeti.wassersteinEDist 2 P Q
      ≤ TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) +
          TauCeti.wassersteinEDist 2 (ouFlowLaw P t) Q :=
        TauCeti.wassersteinEDist_triangle hd (by norm_num) P (ouFlowLaw P t) Q
    _ ≤ TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) +
          (TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (ouFlowLaw Q t) +
            TauCeti.wassersteinEDist 2 (ouFlowLaw Q t) Q) := by
        gcongr
        exact TauCeti.wassersteinEDist_triangle hd (by norm_num) (ouFlowLaw P t)
          (ouFlowLaw Q t) Q
    _ = TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (ouFlowLaw Q t) +
          TauCeti.wassersteinEDist 2 P (ouFlowLaw P t) +
          TauCeti.wassersteinEDist 2 Q (ouFlowLaw Q t) := by
        rw [TauCeti.wassersteinEDist_comm hd 2 (ouFlowLaw Q t) Q]
        abel

end CouplingPerturbation

/-! ### Score velocity bound, continuity equation, and Benamou--Brenier estimates -/

section ContinuityAndAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ouFlowVelocity_eq_integral_reverse (P : Measure E) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (u : E) :
    ouFlowVelocity P t u =
      ∫ x, (-((1 - (ouSigma t ^ 2)⁻¹) • u + (Real.exp (-t) / ouSigma t ^ 2) • x))
        ∂(ouReverseKernel P (ouSigma t) u) := by
  have hσ₀ : 0 < ouSigma t := ouSigma_pos ht
  have hσ_lt : ouSigma t < 1 := ouSigma_lt_one t
  have hσ₁ : ouSigma t ≤ 1 := hσ_lt.le
  have hscore := ouScore_eq_ouReverseKernel P hσ₀ hσ₁ u
  rw [sqrt_one_sub_ouSigma_sq ht.le] at hscore
  have hint_id : Integrable (fun x : E ↦ x) (ouReverseKernel P (ouSigma t) u) :=
    integrable_id_ouReverseKernel P hσ₀ hσ_lt u
  have hconst_int :
      Integrable (fun _ : E ↦ (1 - (ouSigma t ^ 2)⁻¹) • u) (ouReverseKernel P (ouSigma t) u) :=
    integrable_const _
  have hsmul_int :
      Integrable (fun x : E ↦ (Real.exp (-t) / ouSigma t ^ 2) • x)
        (ouReverseKernel P (ouSigma t) u) :=
    hint_id.smul _
  rw [integral_neg, integral_add hconst_int hsmul_int, integral_const, probReal_univ, one_smul,
    integral_smul, ouFlowVelocity_def, hscore, sub_smul, one_smul, neg_smul]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ouFlowVelocity_reverse_apply_ouPerturb {t : ℝ} (ht : 0 < t) (p : E × E) :
    -((1 - (ouSigma t ^ 2)⁻¹) • ouPerturb (ouSigma t) p +
        (Real.exp (-t) / ouSigma t ^ 2) • p.1) =
      (-Real.exp (-t)) • p.1 + (Real.exp (-2 * t) / ouSigma t) • p.2 := by
  have hσ₀ : 0 < ouSigma t := ouSigma_pos ht
  have hσsq : ouSigma t ^ 2 = 1 - Real.exp (-2 * t) := ouSigma_sq_of_nonneg ht.le
  have hσne : ouSigma t ≠ 0 := hσ₀.ne'
  have hc1 : -((1 - (ouSigma t ^ 2)⁻¹) * Real.exp (-t) +
      Real.exp (-t) / ouSigma t ^ 2) = -Real.exp (-t) := by
    field_simp [hσne]; ring
  have hc2 : -((1 - (ouSigma t ^ 2)⁻¹) * ouSigma t) =
      Real.exp (-2 * t) / ouSigma t := by
    have h1sub : -(ouSigma t ^ 2 - 1) = Real.exp (-2 * t) := by linarith [hσsq]
    field_simp [hσne]
    rw [← neg_mul]
    linarith [h1sub]
  rw [ouPerturb_ouSigma_apply ht.le, smul_add, smul_smul, smul_smul]
  calc -(((1 - (ouSigma t ^ 2)⁻¹) * Real.exp (-t)) • p.1 +
        ((1 - (ouSigma t ^ 2)⁻¹) * ouSigma t) • p.2 +
        (Real.exp (-t) / ouSigma t ^ 2) • p.1)
      = (-((1 - (ouSigma t ^ 2)⁻¹) * Real.exp (-t) +
          Real.exp (-t) / ouSigma t ^ 2)) • p.1 +
        (-((1 - (ouSigma t ^ 2)⁻¹) * ouSigma t)) • p.2 := by
          rw [neg_smul, neg_smul, add_smul]; abel
    _ = (-Real.exp (-t)) • p.1 + (Real.exp (-2 * t) / ouSigma t) • p.2 := by
          rw [hc1, hc2]

private lemma lintegral_enorm_sq_ouFlowVelocity_le (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {t : ℝ} (ht : 0 < t) :
    ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) ∂ouFlowLaw P t ≤
      ENNReal.ofReal (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t)))) := by
  have hσ₀ : 0 < ouSigma t := ouSigma_pos ht
  have hσ₁ : ouSigma t ≤ 1 := ouSigma_le_one t
  let g : E × E → E :=
    fun q ↦ -((1 - (ouSigma t ^ 2)⁻¹) • q.1 + (Real.exp (-t) / ouSigma t ^ 2) • q.2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hpt : ∀ u : E,
      ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x, ‖g (u, x)‖ₑ ^ (2 : ℝ) ∂(ouReverseKernel P (ouSigma t) u) := fun u ↦ by
    rw [ouFlowVelocity_eq_integral_reverse P ht u]
    have h1 : ‖∫ x, g (u, x) ∂(ouReverseKernel P (ouSigma t) u)‖ₑ ≤
        ∫⁻ x, ‖g (u, x)‖ₑ ∂(ouReverseKernel P (ouSigma t) u) :=
      eNorm_integral_le_lintegral_eNorm _
    have h2 : ∫⁻ x, ‖g (u, x)‖ₑ ∂(ouReverseKernel P (ouSigma t) u) ≤
        (∫⁻ x, ‖g (u, x)‖ₑ ^ (2 : ℝ) ∂(ouReverseKernel P (ouSigma t) u)) ^ (1 / 2 : ℝ) := by
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (ouReverseKernel P (ouSigma t) u)
        Real.HolderConjugate.two_two
        (f := fun x ↦ ‖g (u, x)‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
        (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.eNorm.aemeasurable
        aemeasurable_const
      simpa using hhol
    have h3 := ENNReal.rpow_le_rpow (h1.trans h2) (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      using h3
  calc ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) ∂ouFlowLaw P t
      ≤ ∫⁻ u, ∫⁻ x, ‖g (u, x)‖ₑ ^ (2 : ℝ) ∂(ouReverseKernel P (ouSigma t) u) ∂ouFlowLaw P t :=
        lintegral_mono hpt
    _ = ∫⁻ q, ‖g q‖ₑ ^ (2 : ℝ) ∂((ouLaw P (ouSigma t)) ⊗ₘ (ouReverseKernel P (ouSigma t))) := by
        rw [ouFlowLaw_def, Measure.lintegral_compProd (hg_cont.measurable.eNorm.pow_const _)]
    _ = ∫⁻ q, ‖g q‖ₑ ^ (2 : ℝ) ∂((P.prod (stdGaussian E)).map
          (fun p : E × E ↦ (ouPerturb (ouSigma t) p, p.1))) := by
        rw [compProd_ouLaw_ouReverseKernel_eq P hσ₀.le hσ₁]
    _ = ∫⁻ p : E × E, ‖g (ouPerturb (ouSigma t) p, p.1)‖ₑ ^ (2 : ℝ) ∂(P.prod (stdGaussian E)) := by
        rw [lintegral_map (hg_cont.measurable.eNorm.pow_const _)
          ((measurable_ouPerturb _).prodMk measurable_fst)]
    _ = ENNReal.ofReal (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t)))) := by
        have hpt2 : ∀ p : E × E,
            ‖g (ouPerturb (ouSigma t) p, p.1)‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (‖(-Real.exp (-t)) • p.1 +
                (Real.exp (-2 * t) / ouSigma t) • p.2‖ ^ 2) := fun p ↦ by
          dsimp only [g]
          rw [ouFlowVelocity_reverse_apply_ouPerturb ht p, ENNReal.rpow_two, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
        simp_rw [hpt2]
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_norm_sq_add_smul_prod_stdGaussian P hP2 (-Real.exp (-t))
            (Real.exp (-2 * t) / ouSigma t))
          (ae_of_all _ fun _ ↦ sq_nonneg _),
          integral_norm_sq_add_smul_prod_stdGaussian P hP2]
        have hexp2 : (-Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
          rw [neg_sq, ← Real.exp_nat_mul]; congr 1; ring
        have hexp4 : (Real.exp (-2 * t) / ouSigma t) ^ 2 =
            Real.exp (-4 * t) / (1 - Real.exp (-2 * t)) := by
          rw [div_pow, ouSigma_sq_of_nonneg ht.le, ← Real.exp_nat_mul]
          congr 2; ring
        rw [hexp2, hexp4]

private lemma continuous_ouFlowVelocity (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    Continuous (ouFlowVelocity P t) := by
  have hscore : Continuous (ouScore P (ouSigma t)) := continuous_ouScore P (ouSigma t)
  have hfun : ouFlowVelocity P t = fun u ↦ -(u + ouScore P (ouSigma t) u) :=
    funext (ouFlowVelocity_def P t)
  rw [hfun]
  fun_prop

/-- **Tweedie--Jensen `L²` score velocity bound**: for `0 < t` and a Borel probability measure `P`
with finite second moment,
`∫ u, ‖ouFlowVelocity P t u‖ ^ 2 ∂ouFlowLaw P t ≤
  exp (-2 t) ∫ ‖x‖² dP + d exp (-4 t) / (1 - exp (-2 t))`. -/
theorem integral_norm_sq_ouFlowVelocity_le (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {t : ℝ} (ht : 0 < t) :
    ∫ u, ‖ouFlowVelocity P t u‖ ^ 2 ∂ouFlowLaw P t ≤
      Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t))) := by
  have hcont_v : Continuous (ouFlowVelocity P t) := continuous_ouFlowVelocity P t
  have hlint := lintegral_enorm_sq_ouFlowVelocity_le P hP2 ht
  have hpt : ∀ u : E, ENNReal.ofReal (‖ouFlowVelocity P t u‖ ^ 2) =
      ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) := fun u ↦ by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hint : Integrable (fun u : E ↦ ‖ouFlowVelocity P t u‖ ^ 2) (ouFlowLaw P t) := by
    refine ⟨(hcont_v.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp_rw [hpt]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hle_ofReal :
      ENNReal.ofReal (∫ u, ‖ouFlowVelocity P t u‖ ^ 2 ∂ouFlowLaw P t) ≤
        ENNReal.ofReal (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simpa only [hpt] using hlint
  have hrhs_nn : 0 ≤ Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
      (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t))) := by
    have h1 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hle_ofReal

private lemma measurable_uncurry_ouFlowVelocity (P : Measure E) [IsProbabilityMeasure P] :
    Measurable (uncurry (ouFlowVelocity P)) := by
  have hker_meas : Measurable (fun q : (ℝ × E) × E ↦ ouKernelPDF q.1.1 q.1.2 q.2) := by
    have hdef : (fun q : (ℝ × E) × E ↦ ouKernelPDF q.1.1 q.1.2 q.2) =
        fun q ↦ if 0 < q.1.1 then
          (2 * π * q.1.1 ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖q.1.2 - √(1 - q.1.1 ^ 2) • q.2‖ ^ 2 / (2 * q.1.1 ^ 2))
        else 0 := by
      ext q; exact ouKernelPDF_def q.1.1 q.1.2 q.2
    rw [hdef]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
      (by fun_prop) measurable_const
  have hpdf_meas : StronglyMeasurable (fun q : ℝ × E ↦ ouSmoothedPDF P q.1 q.2) := by
    have hfun : (fun q : ℝ × E ↦ ouSmoothedPDF P q.1 q.2) =
        fun q : ℝ × E ↦ ∫ x, ouKernelPDF q.1 q.2 x ∂P := by
      ext q; exact ouSmoothedPDF_def P q.1 q.2
    rw [hfun]
    exact StronglyMeasurable.integral_prod_right
      (f := fun (q : ℝ × E) (x : E) ↦ ouKernelPDF q.1 q.2 x) hker_meas.stronglyMeasurable
  have hgrad_integrand_meas :
      Measurable (fun q : (ℝ × E) × E ↦
        ouKernelPDF q.1.1 q.1.2 q.2 •
          (-(q.1.1 ^ 2)⁻¹ • (q.1.2 - √(1 - q.1.1 ^ 2) • q.2))) := by
    refine hker_meas.smul ?_
    have h1 : Measurable (fun q : (ℝ × E) × E ↦ -(q.1.1 ^ 2)⁻¹) := by fun_prop
    have h2 : Measurable (fun q : (ℝ × E) × E ↦ q.1.2 - √(1 - q.1.1 ^ 2) • q.2) := by fun_prop
    exact h1.smul h2
  have hgrad_meas : StronglyMeasurable (fun q : ℝ × E ↦
      ∫ x, ouKernelPDF q.1 q.2 x • (-(q.1 ^ 2)⁻¹ • (q.2 - √(1 - q.1 ^ 2) • x)) ∂P) :=
    StronglyMeasurable.integral_prod_right
      (f := fun (q : ℝ × E) (x : E) ↦
        ouKernelPDF q.1 q.2 x • (-(q.1 ^ 2)⁻¹ • (q.2 - √(1 - q.1 ^ 2) • x)))
      hgrad_integrand_meas.stronglyMeasurable
  have hscore_eq : (fun q : ℝ × E ↦ ouScore P q.1 q.2) =
      fun q ↦ if 0 < q.1 then
        (ouSmoothedPDF P q.1 q.2)⁻¹ •
          ∫ x, ouKernelPDF q.1 q.2 x • (-(q.1 ^ 2)⁻¹ • (q.2 - √(1 - q.1 ^ 2) • x)) ∂P
      else 0 := by
    ext ⟨σ, u⟩
    by_cases hσ : 0 < σ
    · simp only [hσ, ite_true]
      rw [ouScore_eq_inv_smul_gradient P hσ u, (hasGradientAt_ouSmoothedPDF P hσ u).gradient]
    · simp only [hσ, ite_false]
      exact ouScore_of_nonpos P (not_lt.1 hσ) u
  have hscore_meas : Measurable (fun q : ℝ × E ↦ ouScore P q.1 q.2) := by
    rw [hscore_eq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (hpdf_meas.measurable.inv.smul hgrad_meas.measurable) measurable_const
  have hcomp : uncurry (ouFlowVelocity P) =
      fun q : ℝ × E ↦ -(q.2 + ouScore P (ouSigma q.1) q.2) := by
    ext ⟨t, u⟩; exact ouFlowVelocity_def P t u
  rw [hcomp]
  exact (measurable_snd.add
    (hscore_meas.comp
      ((continuous_ouSigma.measurable.comp measurable_fst).prodMk measurable_snd))).neg

private lemma eLpNorm_ouFlowVelocity_le_const (P : Measure E) [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    eLpNorm (ouFlowVelocity P t) 2 (ouFlowLaw P t) ≤
      ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)))) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hcont_v : Continuous (ouFlowVelocity P t) := continuous_ouFlowVelocity P t
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcont_v.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
  have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hden_a : 0 < 1 - Real.exp (-2 * a) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hden_le : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * t) :=
    sub_le_sub_left (Real.exp_le_exp.2 (by linarith)) 1
  have hmom_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_le : Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
      (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t))) ≤
      ∫ x, ‖x‖ ^ 2 ∂P + (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)) := by
    have ht1 : Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P ≤ ∫ x, ‖x‖ ^ 2 ∂P := by
      nlinarith
    have ht2 : Real.exp (-4 * t) / (1 - Real.exp (-2 * t)) ≤ 1 / (1 - Real.exp (-2 * a)) := by
      exact div_le_div₀ zero_le_one h2 hden_a hden_le
    have hd_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    have ht3 : (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t))) ≤
        (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)) := by
      calc (Module.finrank ℝ E : ℝ) * (Real.exp (-4 * t) / (1 - Real.exp (-2 * t)))
          ≤ (Module.finrank ℝ E : ℝ) * (1 / (1 - Real.exp (-2 * a))) :=
            mul_le_mul_of_nonneg_left ht2 hd_nn
        _ = (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)) := by ring
    linarith
  have hlint : ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) ∂ouFlowLaw P t ≤
      ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂P +
        (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a))) :=
    (lintegral_enorm_sq_ouFlowVelocity_le P hP2 ht).trans (ENNReal.ofReal_le_ofReal hrhs_le)
  have hM_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂P + (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)) := by
    positivity
  calc (∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ^ (2 : ℝ) ∂ouFlowLaw P t) ^ (2 : ℝ)⁻¹
      ≤ (ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)))) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hlint (by norm_num)
    _ = ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a))) ^ (2 : ℝ)⁻¹) :=
        ENNReal.ofReal_rpow_of_nonneg hM_nn (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)))) := by
        rw [Real.sqrt_eq_rpow, one_div]

/-- **Ornstein--Uhlenbeck Fokker--Planck continuity equation**: for `0 < a < b` and a Borel
probability measure `P` with finite second moment, `(ouFlowLaw P, ouFlowVelocity P)` solves the
distributional continuity equation `∂_t P_t + div(v_t P_t) = 0` on `(a, b)`. -/
theorem isContinuityEquation_ouFlowLaw (P : Measure E) [IsProbabilityMeasure P]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    TauCeti.IsContinuityEquation (ouFlowLaw P) (ouFlowVelocity P) a b := by
  let μ_prod : Measure (E × E) := P.prod (stdGaussian E)
  have hmeas_μ : Measurable (ouFlowLaw P) := by
    have hfun : ouFlowLaw P = fun t : ℝ ↦ μ_prod.map (ouPerturb (ouSigma t)) := by
      ext t s; rw [ouFlowLaw_def, ouLaw_def]
    have hγ : Measurable (uncurry fun (t : ℝ) (p : E × E) ↦ ouPerturb (ouSigma t) p) := by
      have hcont : Continuous (fun q : ℝ × (E × E) ↦ ouPerturb (ouSigma q.1) q.2) := by
        simp_rw [ouPerturb_def]; fun_prop
      exact hcont.measurable
    rw [hfun]
    exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (ν := μ_prod) hγ
  have hmeas_v : Measurable (uncurry (ouFlowVelocity P)) :=
    measurable_uncurry_ouFlowVelocity P
  have hmass : ∫⁻ t in Ioo a b, (ouFlowLaw P t) univ ∂volume < ⊤ := by
    simp_rw [measure_univ]
    rw [setLIntegral_const, Real.volume_Ioo, one_mul]
    exact ENNReal.ofReal_lt_top
  have hvel_int : ∫⁻ t in Ioo a b, ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ∂ouFlowLaw P t ∂volume < ⊤ := by
    let M : ℝ := Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P +
      (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)))
    have hpt : ∀ t ∈ Ioo a b,
        ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ∂ouFlowLaw P t ≤ ENNReal.ofReal M := fun t ht_mem ↦ by
      have hcont_v : Continuous (ouFlowVelocity P t) := continuous_ouFlowVelocity P t
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (ouFlowLaw P t)
        Real.HolderConjugate.two_two
        (f := fun u ↦ ‖ouFlowVelocity P t u‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
        hcont_v.measurable.eNorm.aemeasurable aemeasurable_const
      have hle_lp : ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ∂ouFlowLaw P t ≤
          eLpNorm (ouFlowVelocity P t) 2 (ouFlowLaw P t) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcont_v.aestronglyMeasurable]
        simpa [eLpNorm', ENNReal.toReal_ofNat, one_div] using hhol
      exact hle_lp.trans (eLpNorm_ouFlowVelocity_le_const P hP2 ha ht_mem.1.le)
    calc ∫⁻ t in Ioo a b, ∫⁻ u, ‖ouFlowVelocity P t u‖ₑ ∂ouFlowLaw P t ∂volume
        ≤ ∫⁻ _t in Ioo a b, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hpt)
      _ = ENNReal.ofReal M * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hmeas_μ, hmeas_v, hmass, hvel_int, fun φ hφ hφc hφs ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv ℝ
  obtain ⟨Cφ, hCφ_bound⟩ := hfd_cont.bounded_above_of_compact_support hfd_supp
  let C : ℝ := max Cφ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hfd_le : ∀ q : ℝ × E, ‖fderiv ℝ φ q‖ ≤ C := fun q ↦
    (hCφ_bound q).trans (le_max_left _ _)
  let γ : ℝ → E × E → E := fun t p ↦ Real.exp (-t) • p.1 + ouSigma t • p.2
  let w : ℝ → E × E → E := fun t p ↦ (-Real.exp (-t)) • p.1 + (Real.exp (-2 * t) / ouSigma t) • p.2
  let Φ : ℝ → ℝ := fun t ↦ ∫ p : E × E, φ (t, γ t p) ∂μ_prod
  let Ψ : ℝ → ℝ := fun t ↦ ∫ p : E × E, fderiv ℝ φ (t, γ t p) (1, w t p) ∂μ_prod
  have hbound_int : Integrable
      (fun p : E × E ↦ C * (1 + ‖p.1‖ + (1 / ouSigma (a / 2)) * ‖p.2‖)) μ_prod := by
    have h1 : Integrable (fun p : E × E ↦ ‖p.1‖) μ_prod :=
      (integrable_norm_of_integrable_norm_sq hP2).comp_fst (stdGaussian E)
    have h2 : Integrable (fun p : E × E ↦ ‖p.2‖) μ_prod :=
      (integrable_norm_of_integrable_norm_sq (integrable_norm_sq_stdGaussian (E := E))).comp_snd P
    exact (((integrable_const (1 : ℝ)).add h1).add (h2.const_mul _)).const_mul C
  have hderiv_bound : ∀ {s : ℝ}, a / 2 < s → ∀ p : E × E,
      ‖fderiv ℝ φ (s, γ s p) (1, w s p)‖ ≤ C * (1 + ‖p.1‖ + (1 / ouSigma (a / 2)) * ‖p.2‖) := by
    intro s hs p
    have hs_pos : 0 < s := lt_trans (half_pos ha) hs
    have hσa_pos : 0 < ouSigma (a / 2) := ouSigma_pos (half_pos ha)
    have hσ_mono : ouSigma (a / 2) ≤ ouSigma s := by
      rw [ouSigma_def, ouSigma_def]
      exact Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.2 (by linarith)) 1)
    have hnorm_w : ‖w s p‖ ≤ ‖p.1‖ + (1 / ouSigma (a / 2)) * ‖p.2‖ := by
      dsimp only [w]
      have h1 : ‖(-Real.exp (-s)) • p.1‖ ≤ ‖p.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [norm_nonneg p.1]
      have h2 : ‖(Real.exp (-2 * s) / ouSigma s) • p.2‖ ≤ (1 / ouSigma (a / 2)) * ‖p.2‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.exp_pos _) (ouSigma_pos hs_pos))]
        have hdiv : Real.exp (-2 * s) / ouSigma s ≤ 1 / ouSigma (a / 2) :=
          div_le_div₀ zero_le_one (Real.exp_le_one_iff.2 (by linarith)) hσa_pos hσ_mono
        exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg p.2)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hpair : ‖((1 : ℝ), w s p)‖ ≤ 1 + ‖w s p‖ := by
      rw [Prod.norm_def, norm_one]
      exact max_le (by linarith [norm_nonneg (w s p)]) (by linarith)
    calc ‖fderiv ℝ φ (s, γ s p) (1, w s p)‖
        ≤ ‖fderiv ℝ φ (s, γ s p)‖ * ‖((1 : ℝ), w s p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (1 + ‖p.1‖ + (1 / ouSigma (a / 2)) * ‖p.2‖) := by
          refine mul_le_mul (hfd_le _) (hpair.trans (by linarith)) (norm_nonneg _) hC_nn
  have hΦ_deriv : ∀ t ∈ uIcc a b, HasDerivAt Φ (Ψ t) t := fun t ht_mem ↦ by
    rw [uIcc_of_le hab.le] at ht_mem
    have hball : Metric.ball t (a / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ha)
    have hball_gt : ∀ s ∈ Metric.ball t (a / 2), a / 2 < s := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [(abs_lt.1 hs).1, ht_mem.1]
    have hpt_deriv : ∀ p : E × E, ∀ s ∈ Metric.ball t (a / 2),
        HasDerivAt (fun r ↦ φ (r, γ r p)) (fderiv ℝ φ (s, γ s p) (1, w s p)) s := fun p s hs ↦ by
      have hs_pos : 0 < s := lt_trans (half_pos ha) (hball_gt s hs)
      have hγ_deriv : HasDerivAt (fun r ↦ γ r p) (w s p) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa using ((hasDerivAt_id s).neg.exp)
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • p.1) ((-Real.exp (-s)) • p.1) s :=
          h1.smul_const p.1
        have h3 : HasDerivAt (fun r : ℝ ↦ ouSigma r • p.2) ((Real.exp (-2 * s) / ouSigma s) • p.2)
            s := (hasDerivAt_ouSigma_pos hs_pos).smul_const p.2
        exact h2.add h3
      have hpair_deriv : HasDerivAt (fun r ↦ (r, γ r p)) (1, w s p) s :=
        (hasDerivAt_id s).prodMk hγ_deriv
      have hφ_fd : HasFDerivAt φ (fderiv ℝ φ (s, γ s p)) (s, γ s p) :=
        (hφ1.differentiable one_ne_zero (s, γ s p)).hasFDerivAt
      exact hφ_fd.comp_hasDerivAt s hpair_deriv
    have hφ_int : Integrable (fun p : E × E ↦ φ (t, γ t p)) μ_prod := by
      obtain ⟨Mφ, hMφ⟩ := hφ1.continuous.bounded_above_of_compact_support hφc
      refine (integrable_const (max Mφ 0)).mono' ?_ (ae_of_all _ fun p ↦
        (hMφ (t, γ t p)).trans (le_max_left _ _))
      have hc : Continuous fun p : E × E ↦ φ (t, γ t p) :=
        hφ1.continuous.comp (continuous_const.prodMk (by dsimp only [γ]; fun_prop))
      exact hc.aestronglyMeasurable
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun p : E × E ↦ φ (s, γ s p)) μ_prod :=
      Filter.Eventually.of_forall fun s ↦
        (hφ1.continuous.comp
          (continuous_const.prodMk (by dsimp only [γ]; fun_prop))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun p : E × E ↦ fderiv ℝ φ (t, γ t p) (1, w t p)) μ_prod := by
      have hc : Continuous fun p : E × E ↦ fderiv ℝ φ (t, γ t p) (1, w t p) := by
        have hc1 : Continuous fun p : E × E ↦ fderiv ℝ φ (t, γ t p) :=
          hfd_cont.comp (continuous_const.prodMk (by dsimp only [γ]; fun_prop))
        have hc2 : Continuous fun p : E × E ↦ ((1 : ℝ), w t p) :=
          continuous_const.prodMk (by dsimp only [w]; fun_prop)
        exact hc1.clm_apply hc2
      exact hc.aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hφ_int hF'_meas
      (ae_of_all _ fun p s hs ↦ hderiv_bound (hball_gt s hs) p) hbound_int
      (ae_of_all _ hpt_deriv)).2
  have hΨ_cont : ContinuousOn Ψ (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    refine continuousOn_of_dominated
      (bound := fun p : E × E ↦ C * (1 + ‖p.1‖ + (1 / ouSigma (a / 2)) * ‖p.2‖)) ?_ ?_
      hbound_int ?_
    · intro t _
      have hc : Continuous fun p : E × E ↦ fderiv ℝ φ (t, γ t p) (1, w t p) := by
        have hc1 : Continuous fun p : E × E ↦ fderiv ℝ φ (t, γ t p) :=
          hfd_cont.comp (continuous_const.prodMk (by dsimp only [γ]; fun_prop))
        have hc2 : Continuous fun p : E × E ↦ ((1 : ℝ), w t p) :=
          continuous_const.prodMk (by dsimp only [w]; fun_prop)
        exact hc1.clm_apply hc2
      exact hc.aestronglyMeasurable
    · intro t ht_mem
      exact ae_of_all _ fun p ↦ hderiv_bound (by linarith [ht_mem.1, half_pos ha]) p
    · refine ae_of_all _ fun p ↦ ?_
      have hc1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ φ (t, γ t p)) (Icc a b) :=
        (hfd_cont.comp (continuous_id.prodMk (by dsimp only [γ]; fun_prop))).continuousOn
      have hc2 : ContinuousOn (fun t : ℝ ↦ ((1 : ℝ), w t p)) (Icc a b) := by
        refine continuousOn_const.prodMk ?_
        dsimp only [w]
        refine ContinuousOn.add (by fun_prop) ?_
        have hdiv : ContinuousOn (fun t : ℝ ↦ Real.exp (-2 * t) / ouSigma t) (Icc a b) :=
          ContinuousOn.div (by fun_prop) continuous_ouSigma.continuousOn fun t ht_mem ↦
            (ouSigma_pos (lt_of_lt_of_le ha ht_mem.1)).ne'
        exact hdiv.smul continuousOn_const
      exact hc1.clm_apply hc2
  have hΨ_eq : ∀ t ∈ Ioo a b,
      Ψ t = ∫ u, fderiv ℝ φ (t, u) (1, ouFlowVelocity P t u) ∂ouFlowLaw P t := fun t ht_mem ↦ by
    have ht : 0 < t := lt_trans ha ht_mem.1
    have hσ₀ : 0 < ouSigma t := ouSigma_pos ht
    have hσ_lt : ouSigma t < 1 := ouSigma_lt_one t
    have hσ₁ : ouSigma t ≤ 1 := hσ_lt.le
    let h : E → E → E :=
      fun u x ↦ -((1 - (ouSigma t ^ 2)⁻¹) • u + (Real.exp (-t) / ouSigma t ^ 2) • x)
    have hh_eq : ∀ p : E × E, w t p = h (ouPerturb (ouSigma t) p) p.1 := fun p ↦
      (ouFlowVelocity_reverse_apply_ouPerturb ht p).symm
    have hγ_eq : ∀ p : E × E, γ t p = ouPerturb (ouSigma t) p := fun p ↦
      (ouPerturb_ouSigma_apply ht.le p.1 p.2).symm
    let F : E × E → ℝ := fun q ↦ fderiv ℝ φ (t, q.1) (1, h q.1 q.2)
    have hF_cont : Continuous F := by
      have hc1 : Continuous fun q : E × E ↦ fderiv ℝ φ (t, q.1) :=
        hfd_cont.comp (continuous_const.prodMk continuous_fst)
      have hc2 : Continuous fun q : E × E ↦ ((1 : ℝ), h q.1 q.2) :=
        continuous_const.prodMk (by dsimp only [h]; fun_prop)
      exact hc1.clm_apply hc2
    have hF_int_prod : Integrable (fun p : E × E ↦ F (ouPerturb (ouSigma t) p, p.1)) μ_prod := by
      refine hbound_int.mono'
        (hF_cont.comp ((continuous_ouPerturb _).prodMk continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      have h1 : F (ouPerturb (ouSigma t) p, p.1) = fderiv ℝ φ (t, γ t p) (1, w t p) := by
        dsimp only [F]; rw [hγ_eq p, hh_eq p]
      rw [h1]
      exact hderiv_bound (by linarith [ht_mem.1, half_pos ha]) p
    have hF_int_comp : Integrable F ((ouLaw P (ouSigma t)) ⊗ₘ (ouReverseKernel P (ouSigma t))) := by
      rw [compProd_ouLaw_ouReverseKernel_eq P hσ₀.le hσ₁]
      exact (integrable_map_measure hF_cont.aestronglyMeasurable
        ((measurable_ouPerturb _).prodMk measurable_fst).aemeasurable).2 hF_int_prod
    have hinner_eq : ∀ u : E,
        ∫ x, F (u, x) ∂(ouReverseKernel P (ouSigma t) u) =
          fderiv ℝ φ (t, u) (1, ouFlowVelocity P t u) := fun u ↦ by
      have hint_id : Integrable (fun x : E ↦ x) (ouReverseKernel P (ouSigma t) u) :=
        integrable_id_ouReverseKernel P hσ₀ hσ_lt u
      have hint_h : Integrable (fun x : E ↦ h u x) (ouReverseKernel P (ouSigma t) u) :=
        ((integrable_const _).add (hint_id.smul _)).neg
      have hint_pair : Integrable (fun x : E ↦ ((1 : ℝ), h u x))
          (ouReverseKernel P (ouSigma t) u) :=
        (integrable_const (1 : ℝ)).prodMk hint_h
      have hcomm := ContinuousLinearMap.integral_comp_comm (fderiv ℝ φ (t, u)) hint_pair
      have hpair_int : ∫ x, ((1 : ℝ), h u x) ∂(ouReverseKernel P (ouSigma t) u) =
          (1, ouFlowVelocity P t u) := by
        refine Prod.ext ?_ ?_
        · have h1 := ContinuousLinearMap.integral_comp_comm
            (ContinuousLinearMap.fst ℝ ℝ E) hint_pair
          simpa [integral_const, probReal_univ] using h1.symm
        · have h2 := ContinuousLinearMap.integral_comp_comm
            (ContinuousLinearMap.snd ℝ ℝ E) hint_pair
          rw [ouFlowVelocity_eq_integral_reverse P ht u]
          exact h2.symm
      simpa only [F, hpair_int] using hcomm
    calc Ψ t
        = ∫ p : E × E, F (ouPerturb (ouSigma t) p, p.1) ∂μ_prod := by
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          dsimp only [F]; rw [hγ_eq p, hh_eq p]
      _ = ∫ q : E × E, F q ∂(μ_prod.map (fun p : E × E ↦ (ouPerturb (ouSigma t) p, p.1))) :=
          (integral_map ((measurable_ouPerturb _).prodMk measurable_fst).aemeasurable
            hF_cont.aestronglyMeasurable).symm
      _ = ∫ q : E × E, F q ∂((ouLaw P (ouSigma t)) ⊗ₘ (ouReverseKernel P (ouSigma t))) := by
          rw [compProd_ouLaw_ouReverseKernel_eq P hσ₀.le hσ₁]
      _ = ∫ u, ∫ x, F (u, x) ∂(ouReverseKernel P (ouSigma t) u) ∂ouFlowLaw P t := by
          rw [ouFlowLaw_def, Measure.integral_compProd hF_int_comp]
      _ = ∫ u, fderiv ℝ φ (t, u) (1, ouFlowVelocity P t u) ∂ouFlowLaw P t := by
          simp_rw [hinner_eq]
  have hΦ_zero : ∀ t, t ∉ Ioo a b → Φ t = 0 := fun t ht_not ↦ by
    have hφ0 : ∀ p : E × E, φ (t, γ t p) = 0 := fun p ↦ by
      by_contra hne
      have hmem : (t, γ t p) ∈ tsupport φ := subset_tsupport φ hne
      exact ht_not (hφs hmem).1
    simp [Φ, hφ0]
  have hΦa : Φ a = 0 := hΦ_zero a (fun h ↦ lt_irrefl a h.1)
  have hΦb : Φ b = 0 := hΦ_zero b (fun h ↦ lt_irrefl b h.2)
  calc ∫ t in Ioo a b, ∫ u, fderiv ℝ φ (t, u) (1, ouFlowVelocity P t u) ∂ouFlowLaw P t
      = ∫ t in Ioo a b, Ψ t := (setIntegral_congr_fun measurableSet_Ioo hΨ_eq).symm
    _ = ∫ t in Ioc a b, Ψ t := (integral_Ioc_eq_integral_Ioo).symm
    _ = ∫ t in a..b, Ψ t := (intervalIntegral.integral_of_le hab.le).symm
    _ = Φ b - Φ a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hΨ_cont.intervalIntegrable
    _ = 0 := by rw [hΦa, hΦb, sub_self]

/-- **Benamou--Brenier score-action `W₂` bound along the OU flow**: for `0 < a < b` and a Borel
probability measure `P` with finite second moment,
`W₂(P_a, P_b)² ≤ (b - a) * benamouBrenierAction 2 a b (fun t ↦ ⟨ouFlowLaw P t, _⟩)
  (ouFlowVelocity P)`. -/
theorem wassersteinEDist_two_sq_ouFlowLaw_le_benamouBrenierAction (P : Measure E)
    [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw P a) (ouFlowLaw P b) ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) *
        PaperLib.MeasureTheory.benamouBrenierAction 2 a b
          (fun t ↦ ⟨ouFlowLaw P t, inferInstance⟩) (ouFlowVelocity P) := by
  let ν : ℝ → FiniteMeasure E := fun t ↦ (ouFlowProb P t).toFiniteMeasure
  have hcont : ContinuousOn ν (Icc a b) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp (continuous_ouFlowProb P)).continuousOn
  have hcurve : PaperLib.MeasureTheory.IsBenamouBrenierCurve (ouFlowLaw P a) (ouFlowLaw P b) a b
      ν (ouFlowVelocity P) :=
    PaperLib.MeasureTheory.isBenamouBrenierCurve_iff.2
      ⟨hcont, rfl, rfl, isContinuityEquation_ouFlowLaw P ha hab hP2⟩
  exact PaperLib.MeasureTheory.wassersteinEDist_two_sq_le_benamouBrenierAction hab.le hcurve

/-- **Reparametrized `L²`-speed `W₂` bound along the OU flow**: for `0 < a < b` and a Borel
probability measure `P` with finite second moment,
`W₂(P_a, P_b) ≤ ∫⁻ t in Set.Ioo a b, eLpNorm (ouFlowVelocity P t) 2 (ouFlowLaw P t)`. -/
theorem wassersteinEDist_two_ouFlowLaw_le_integral_eLpNorm (P : Measure E)
    [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw P a) (ouFlowLaw P b) ≤
      ∫⁻ t in Set.Ioo a b, eLpNorm (ouFlowVelocity P t) 2 (ouFlowLaw P t) := by
  let μ : ℝ → TauCeti.WassersteinSpace 2 E := fun t ↦
    TauCeti.WassersteinSpace.mk (ouFlowProb P t) (hasFiniteMoment_two_ouFlowProb P hP2 t)
  have hμ_coe : ∀ t : ℝ, ((μ t : ProbabilityMeasure E) : Measure E) = ouFlowLaw P t := fun t ↦ by
    dsimp only [μ]
    rw [TauCeti.WassersteinSpace.coe_mk]
    rfl
  have hμ_cont : ContinuousOn μ (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht_mem
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let g : ℝ → ℝ := fun s ↦ (Real.exp (-s) - Real.exp (-t)) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P +
      (Module.finrank ℝ E : ℝ) * (ouSigma s - ouSigma t) ^ 2
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hg_t : g t = 0 := by simp [g]
    have hnhds : ∀ᶠ s in 𝓝 t, g s < ε ^ 2 := by
      have h0 : g t < ε ^ 2 := by rw [hg_t]; positivity
      exact hg_cont.continuousAt.eventually (Iio_mem_nhds h0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hnhds
    refine ⟨δ, hδ_pos, fun s hs_mem hst ↦ ?_⟩
    have hs_nn : 0 ≤ s := le_trans ha.le hs_mem.1
    have ht_nn : 0 ≤ t := le_trans ha.le ht_mem.1
    have hdist_sq : edist (μ s) (μ t) ^ (2 : ℝ) ≤ ENNReal.ofReal (g s) := by
      rw [TauCeti.WassersteinSpace.edist_def, hμ_coe, hμ_coe]
      exact wassersteinEDist_two_sq_ouFlowLaw_sub_le P hP2 hs_nn ht_nn
    have hgs_lt : g s < ε ^ 2 := hδ hst
    have hlt_sq : edist (μ s) (μ t) ^ (2 : ℝ) < ENNReal.ofReal ε ^ (2 : ℝ) := by
      refine lt_of_le_of_lt hdist_sq ?_
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hε.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 hgs_lt
    have hed_lt : edist (μ s) (μ t) < ENNReal.ofReal ε := by
      have h1 := ENNReal.rpow_lt_rpow hlt_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
        using h1
    rw [dist_edist]
    exact ENNReal.toReal_lt_of_lt_ofReal hed_lt
  have hfin : ∫⁻ r in Ioo a b,
      eLpNorm (ouFlowVelocity P r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ (∞ : ℝ≥0∞) := by
    simp_rw [hμ_coe]
    let M : ℝ := Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P +
      (Module.finrank ℝ E : ℝ) / (1 - Real.exp (-2 * a)))
    have hle : ∫⁻ r in Ioo a b,
        eLpNorm (ouFlowVelocity P r) 2 (ouFlowLaw P r) ≤
        ENNReal.ofReal M * ENNReal.ofReal (b - a) := by
      calc ∫⁻ r in Ioo a b, eLpNorm (ouFlowVelocity P r) 2 (ouFlowLaw P r)
          ≤ ∫⁻ _r in Ioo a b, ENNReal.ofReal M :=
            setLIntegral_mono_ae aemeasurable_const
              (ae_of_all _ fun r hr ↦ eLpNorm_ouFlowVelocity_le_const P hP2 ha hr.1.le)
        _ = ENNReal.ofReal M * ENNReal.ofReal (b - a) := by
            rw [setLIntegral_const, Real.volume_Ioo]
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have hce : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) (ouFlowVelocity P) a b := by
    have hfun : (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) = ouFlowLaw P :=
      funext hμ_coe
    rw [hfun]
    exact isContinuityEquation_ouFlowLaw P ha hab hP2
  have hmain := MeasureTheory.edist_le_lintegral_eLpNorm_of_isContinuityEquation hμ_cont hce hfin
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  rw [TauCeti.WassersteinSpace.edist_def] at hmain
  simpa only [hμ_coe] using hmain

end ContinuityAndAction

/-! ### Relative entropy upper bound and Talagrand / Otto--Villani inequality -/

section KLAndTalagrand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Explicit relative entropy bound along the OU flow**: for `0 < t` and a Borel probability
measure `P` with finite second moment, `klDiv (ouFlowLaw P t) (stdGaussian E)` is finite and
bounded above by
`-(d / 2) * log (1 - exp (-2 t)) + (1 / 2) * (exp (-2 t) * ∫ ‖x‖² dP + d * (1 - exp (-2 t)))`. -/
theorem klDiv_ouFlowLaw_stdGaussian_le (P : Measure E) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (hP2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    InformationTheory.klDiv (ouFlowLaw P t) (stdGaussian E) ≤
      ENNReal.ofReal (-(Module.finrank ℝ E : ℝ) / 2 * Real.log (1 - Real.exp (-2 * t)) +
        (1 / 2) * (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
          (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-2 * t)))) := by
  have hσ₀ : 0 < ouSigma t := ouSigma_pos ht
  have hσsq : ouSigma t ^ 2 = 1 - Real.exp (-2 * t) := ouSigma_sq_of_nonneg ht.le
  have hσsq_pos : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let q : E → ℝ := ouSmoothedPDF P (ouSigma t)
  let φ : E → ℝ := fun u ↦ (2 * π) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / 2)
  let r : E → ℝ := fun u ↦ q u / φ u
  have hφ_pos : ∀ u : E, 0 < φ u := fun u ↦ by
    dsimp only [φ]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hq_pos : ∀ u : E, 0 < q u := fun u ↦ ouSmoothedPDF_pos P hσ₀ u
  have hr_pos : ∀ u : E, 0 < r u := fun u ↦ div_pos (hq_pos u) (hφ_pos u)
  have hq_meas : Measurable q := measurable_ouSmoothedPDF P (ouSigma t)
  have hφ_meas : Measurable φ := by dsimp only [φ]; fun_prop
  have hr_meas : Measurable r := hq_meas.div hφ_meas
  have hP_dens : ouFlowLaw P t = volume.withDensity fun u ↦ ENNReal.ofReal (q u) := by
    rw [ouFlowLaw_def]; exact ouLaw_eq_withDensity P hσ₀
  have hG_dens : stdGaussian E = volume.withDensity fun u ↦ ENNReal.ofReal (φ u) :=
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hP_ac_vol : ouFlowLaw P t ≪ volume := by
    rw [hP_dens]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac_G : volume ≪ stdGaussian E := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hGs ↦ ?_
    rw [hG_dens, withDensity_apply _ hs] at hGs
    have hae : ∀ᵐ u ∂volume.restrict s, ENNReal.ofReal (φ u) = 0 :=
      (lintegral_eq_zero_iff hφ_meas.ennreal_ofReal).1 hGs
    have hnone : ∀ u, ENNReal.ofReal (φ u) ≠ 0 := fun u ↦
      (ENNReal.ofReal_pos.2 (hφ_pos u)).ne'
    have hnull : ∀ᵐ u ∂volume.restrict s, False := hae.mono fun u hu ↦ hnone u hu
    simpa [Measure.restrict_apply_univ] using ae_iff.1 hnull
  have hac : ouFlowLaw P t ≪ stdGaussian E := hP_ac_vol.trans hvol_ac_G
  have hP_withDens_G :
      ouFlowLaw P t = (stdGaussian E).withDensity fun u ↦ ENNReal.ofReal (r u) := by
    rw [hG_dens, ← withDensity_mul volume hφ_meas.ennreal_ofReal hr_meas.ennreal_ofReal, hP_dens]
    refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hφ_pos u).le, mul_div_cancel₀ _ (hφ_pos u).ne']
  have hrn : (ouFlowLaw P t).rnDeriv (stdGaussian E) =ᵐ[stdGaussian E]
      fun u ↦ ENNReal.ofReal (r u) := by
    rw [hP_withDens_G]
    exact Measure.rnDeriv_withDensity (stdGaussian E) hr_meas.ennreal_ofReal
  rw [InformationTheory.klDiv_eq_lintegral_klFun]
  simp only [hac, ite_true]
  have hkl_congr :
      ∫⁻ u, ENNReal.ofReal (InformationTheory.klFun
          (((ouFlowLaw P t).rnDeriv (stdGaussian E) u).toReal)) ∂stdGaussian E =
        ∫⁻ u, ENNReal.ofReal (InformationTheory.klFun (r u)) ∂stdGaussian E := by
    refine lintegral_congr_ae (hrn.mono fun u hu ↦ ?_)
    dsimp only
    rw [hu, ENNReal.toReal_ofReal (hr_pos u).le]
  rw [hkl_congr]
  let c : ℝ := -d / 2 * Real.log (1 - Real.exp (-2 * t))
  let g : E → ℝ := fun u ↦ r u * (c + ‖u‖ ^ 2 / 2) + 1 - r u
  have hlog_le : ∀ u : E, Real.log (r u) ≤ c + ‖u‖ ^ 2 / 2 := fun u ↦ by
    have hqu : q u ≤ (2 * π * ouSigma t ^ 2) ^ (-d / 2) := ouSmoothedPDF_le P hσ₀ u
    have hdiv_le : r u ≤ (1 - Real.exp (-2 * t)) ^ (-d / 2) * Real.exp (‖u‖ ^ 2 / 2) := by
      dsimp only [r, φ]
      rw [div_le_iff₀ (hφ_pos u)]
      have hrpow_split : (2 * π * ouSigma t ^ 2) ^ (-d / 2) =
          (2 * π) ^ (-d / 2) * (1 - Real.exp (-2 * t)) ^ (-d / 2) := by
        rw [hσsq, Real.mul_rpow (by positivity) hσsq_pos.le]
      have hexp_cancel : Real.exp (‖u‖ ^ 2 / 2) * Real.exp (-‖u‖ ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show ‖u‖ ^ 2 / 2 + -‖u‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
      calc q u
          ≤ (2 * π) ^ (-d / 2) * (1 - Real.exp (-2 * t)) ^ (-d / 2) := by
            rwa [← hrpow_split]
        _ = (1 - Real.exp (-2 * t)) ^ (-d / 2) * Real.exp (‖u‖ ^ 2 / 2) *
            ((2 * π) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / 2)) := by
            calc (2 * π) ^ (-d / 2) * (1 - Real.exp (-2 * t)) ^ (-d / 2)
                = (2 * π) ^ (-d / 2) * (1 - Real.exp (-2 * t)) ^ (-d / 2) * 1 := (mul_one _).symm
              _ = (2 * π) ^ (-d / 2) * (1 - Real.exp (-2 * t)) ^ (-d / 2) *
                    (Real.exp (‖u‖ ^ 2 / 2) * Real.exp (-‖u‖ ^ 2 / 2)) := by rw [hexp_cancel]
              _ = _ := by ring
    have hlog := Real.log_le_log (hr_pos u) hdiv_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hσsq_pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hσsq_pos, Real.log_exp] at hlog
    exact hlog
  have hkl_le_g : ∀ u : E, InformationTheory.klFun (r u) ≤ g u := fun u ↦ by
    dsimp only [InformationTheory.klFun, g]
    have hmul := mul_le_mul_of_nonneg_left (hlog_le u) (hr_pos u).le
    linarith
  have hg_nn : ∀ u : E, 0 ≤ g u := fun u ↦
    (InformationTheory.klFun_nonneg (hr_pos u).le).trans (hkl_le_g u)
  have hr_nn : 0 ≤ᵐ[stdGaussian E] r := ae_of_all _ fun u ↦ (hr_pos u).le
  have hr_int : Integrable r (stdGaussian E) := by
    have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) (ouFlowLaw P t) := integrable_const 1
    rw [hP_withDens_G,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hr_meas.aemeasurable hr_nn] at h1
    simpa [smul_eq_mul] using h1
  have hr_integral : ∫ u, r u ∂stdGaussian E = 1 := by
    have h1 := TauCeti.Probability.integral_withDensity_ofReal hr_meas.aemeasurable hr_nn
      (fun _ : E ↦ (1 : ℝ))
    rw [← hP_withDens_G] at h1
    simpa [integral_const, probReal_univ, smul_eq_mul] using h1.symm
  have hr_sq_int : Integrable (fun u : E ↦ r u * ‖u‖ ^ 2) (stdGaussian E) := by
    have h2 := integrable_norm_sq_ouFlowLaw P hP2 t
    rw [hP_withDens_G,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hr_meas.aemeasurable hr_nn] at h2
    simpa [smul_eq_mul] using h2
  have hr_sq_integral : ∫ u, r u * ‖u‖ ^ 2 ∂stdGaussian E = ∫ u, ‖u‖ ^ 2 ∂ouFlowLaw P t := by
    have h2 := TauCeti.Probability.integral_withDensity_ofReal hr_meas.aemeasurable hr_nn
      (fun u : E ↦ ‖u‖ ^ 2)
    rw [← hP_withDens_G] at h2
    simpa [smul_eq_mul] using h2.symm
  have hg_eq : g = fun u ↦ (c * r u + (1 / 2) * (r u * ‖u‖ ^ 2)) + (1 - r u) := by
    ext u; dsimp only [g]; ring
  have hg_int : Integrable g (stdGaussian E) := by
    rw [hg_eq]
    exact ((hr_int.const_mul c).add (hr_sq_int.const_mul (1 / 2))).add
      ((integrable_const (1 : ℝ)).sub hr_int)
  have hg_integral : ∫ u, g u ∂stdGaussian E =
      c + (1 / 2) * (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P + d * (1 - Real.exp (-2 * t))) := by
    rw [hg_eq]
    dsimp only
    rw [integral_add (f := fun u ↦ c * r u + (1 / 2) * (r u * ‖u‖ ^ 2)) (g := fun u ↦ 1 - r u)
        ((hr_int.const_mul c).add (hr_sq_int.const_mul (1 / 2)))
        ((integrable_const (1 : ℝ)).sub hr_int),
      integral_add (f := fun u ↦ c * r u) (g := fun u ↦ (1 / 2) * (r u * ‖u‖ ^ 2))
        (hr_int.const_mul c) (hr_sq_int.const_mul (1 / 2)),
      integral_sub (f := fun _ ↦ (1 : ℝ)) (g := r) (integrable_const (1 : ℝ)) hr_int,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      hr_integral, hr_sq_integral, integral_norm_sq_ouFlowLaw P hP2 ht.le]
    dsimp only [d]
    ring
  calc ∫⁻ u, ENNReal.ofReal (InformationTheory.klFun (r u)) ∂stdGaussian E
      ≤ ∫⁻ u, ENNReal.ofReal (g u) ∂stdGaussian E :=
        lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hkl_le_g u)
    _ = ENNReal.ofReal (∫ u, g u ∂stdGaussian E) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)).symm
    _ = ENNReal.ofReal (-(Module.finrank ℝ E : ℝ) / 2 * Real.log (1 - Real.exp (-2 * t)) +
          (1 / 2) * (Real.exp (-2 * t) * ∫ x, ‖x‖ ^ 2 ∂P +
            (Module.finrank ℝ E : ℝ) * (1 - Real.exp (-2 * t)))) := by
        rw [hg_integral]

/-- **Talagrand / Otto--Villani quadratic transportation--entropy bound along the OU flow**:
for every Borel probability measure `P` on `E` and every `t : ℝ`,
`(1 / 2) * W₂(ouFlowLaw P t, stdGaussian E)² ≤ klDiv (ouFlowLaw P t) (stdGaussian E)`. -/
theorem wassersteinEDist_two_sq_ouFlowLaw_stdGaussian_le_klDiv (P : Measure E)
    [IsProbabilityMeasure P] (t : ℝ) :
    (1 / 2 : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (stdGaussian E) ^ (2 : ℝ) ≤
      InformationTheory.klDiv (ouFlowLaw P t) (stdGaussian E) := by
  have htal := InformationTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian
    (ouFlowLaw P t)
  rw [ENNReal.rpow_two]
  calc (1 / 2 : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (ouFlowLaw P t) (stdGaussian E) ^ 2
      ≤ (1 / 2 : ℝ≥0∞) * (2 * InformationTheory.klDiv (ouFlowLaw P t) (stdGaussian E)) := by
        gcongr
    _ = InformationTheory.klDiv (ouFlowLaw P t) (stdGaussian E) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end KLAndTalagrand

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Gaussian fixed-point witness: along `stdGaussian ℝ`, the OU flow is stationary and its score
velocity vanishes identically for every `t > 0`. -/
example {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ouFlowLaw (stdGaussian ℝ) t = stdGaussian ℝ ∧ ouFlowVelocity (stdGaussian ℝ) t u = 0 := by
  refine ⟨ouFlowLaw_stdGaussian t, ?_⟩
  rw [ouFlowVelocity_def, ouScore_stdGaussian (ouSigma_pos ht) (ouSigma_le_one t) u, add_neg_cancel,
    neg_zero]

/-- Sharpness of the synchronous-coupling contraction rate `e^{-t}`: on `ℝ`, the Dirac laws
`Measure.dirac 0` and `Measure.dirac 1` evolve to equal-variance Gaussian laws whose `W₂` distance
attains exact equality `W₂(P_t, Q_t) = e^{-t} W₂(P, Q)`. -/
example {t : ℝ} (ht : 0 < t) :
    TauCeti.wassersteinEDist 2 (ouFlowLaw (Measure.dirac (0 : ℝ)) t)
        (ouFlowLaw (Measure.dirac (1 : ℝ)) t) =
      ENNReal.ofReal (Real.exp (-t)) *
        TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
  have hlaw : ∀ x : ℝ, ouFlowLaw (Measure.dirac x) t =
      gaussianReal (Real.exp (-t) * x) (Real.toNNReal (ouSigma t ^ 2)) := fun x ↦ by
    have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
      have hdens := TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ
      rw [hdens, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs,
        sq_abs, Module.finrank_self, Nat.cast_one, Real.sqrt_eq_rpow]
      congr 1
      rw [← Real.rpow_neg (by positivity), neg_div, one_div]
    rw [ouFlowLaw_def, ouLaw_def, Measure.dirac_prod, Measure.map_map (measurable_ouPerturb _)
      measurable_prodMk_left]
    have hcomp : (ouPerturb (ouSigma t) ∘ Prod.mk x) =
        (fun w : ℝ ↦ Real.exp (-t) * x + w) ∘ (fun z : ℝ ↦ ouSigma t * z) := by
      ext z
      rw [Function.comp_apply, Function.comp_apply, ouPerturb_ouSigma_apply ht.le, smul_eq_mul,
        smul_eq_mul]
    rw [hcomp, hstd, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp only [mul_zero, zero_add, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hlaw 0, hlaw 1, mul_zero, mul_one,
    InformationTheory.wassersteinEDist_two_gaussianReal_same_var,
    TauCeti.wassersteinEDist_dirac_dirac (by norm_num)]
  simp [abs_of_pos (Real.exp_pos (-t)), edist_dist]

/-- Non-vacuity witness on `ℝ` for the isotropic self-smoothing bound, Fokker--Planck continuity
equation, Benamou--Brenier action bound, and finite-KL Talagrand bound at `P = Measure.dirac 1`. -/
example :
    TauCeti.IsContinuityEquation (ouFlowLaw (Measure.dirac (1 : ℝ)))
      (ouFlowVelocity (Measure.dirac (1 : ℝ))) 1 2 ∧
    InformationTheory.klDiv (ouFlowLaw (Measure.dirac (1 : ℝ)) 1) (stdGaussian ℝ) ≠ ⊤ := by
  have hP2 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (Measure.dirac (1 : ℝ)) :=
    integrable_dirac (by norm_num)
  refine ⟨isContinuityEquation_ouFlowLaw (Measure.dirac (1 : ℝ)) zero_lt_one one_lt_two hP2, ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_ouFlowLaw_stdGaussian_le (Measure.dirac (1 : ℝ)) zero_lt_one hP2)

end Witnesses

end PaperLib.ProbabilityTheory
