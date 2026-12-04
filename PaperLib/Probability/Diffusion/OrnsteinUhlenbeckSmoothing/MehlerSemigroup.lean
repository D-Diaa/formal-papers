/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.SemigroupPropagation
public import PaperLib.Probability.LogSobolev.Hypercontractivity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multivariate Ornstein--Uhlenbeck (Mehler) Semigroup and Generator

This module develops the analytical and probabilistic properties of the multivariate
Ornstein--Uhlenbeck (Mehler) semigroup `ProbabilityTheory.stdGaussianMehler` on a
finite-dimensional real inner product space `E` equipped with its standard Gaussian probability
measure `stdGaussian E`:
$$P_t f(x) = \int_E f\bigl(e^{-t} x + \sigma(t)\,y\bigr)\,\mathrm{d}\gamma(y),
\qquad \sigma(t) = \sqrt{1 - e^{-2t}}.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.ouSigma`: the Ornstein--Uhlenbeck noise scale
  $\sigma(t) = \sqrt{1 - e^{-2t}}$.
- `PaperLib.ProbabilityTheory.ouGenerator`: the Ornstein--Uhlenbeck generator
  $\mathcal{L}_{\mathrm{OU}} f(x) = \Delta f(x) - \langle x, \nabla f(x) \rangle$.

## Main results

- `PaperLib.ProbabilityTheory.stdGaussianMehler_smul`,
  `PaperLib.ProbabilityTheory.stdGaussianMehler_sub`,
  `PaperLib.ProbabilityTheory.stdGaussianMehler_mono`,
  `PaperLib.ProbabilityTheory.abs_stdGaussianMehler_le`,
  `PaperLib.ProbabilityTheory.lipschitzWith_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.continuous_stdGaussianMehler_of_polyGrowth`,
  `PaperLib.ProbabilityTheory.continuous_stdGaussianMehler_of_bounded`,
  `PaperLib.ProbabilityTheory.integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler`:
  algebraic, monotonicity, Lipschitz contraction, continuity, and forward-channel duality
  properties.
- `PaperLib.ProbabilityTheory.integral_stdGaussianMehler_eq`,
  `PaperLib.ProbabilityTheory.stdGaussianMehler_add`,
  `PaperLib.ProbabilityTheory.stdGaussianMehler_add_of_polyGrowth`,
  `PaperLib.ProbabilityTheory.integral_mul_stdGaussianMehler_comm`,
  `PaperLib.ProbabilityTheory.integral_mul_stdGaussianMehler_comm_of_bounded`,
  `PaperLib.ProbabilityTheory.memLp_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.integral_stdGaussianMehler_sq_le`:
  Gaussian invariance, semigroup composition law, $L^2(\gamma)$ symmetry, and $L^2(\gamma)$
  contraction.
- `PaperLib.ProbabilityTheory.hasFDerivAt_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.fderiv_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.hasGradientAt_stdGaussianMehler_of_polyGrowth`,
  `PaperLib.ProbabilityTheory.gradient_stdGaussianMehler_of_polyGrowth`,
  `PaperLib.ProbabilityTheory.hasDerivAt_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.hasDerivAt_stdGaussianMehler_eq_ouGenerator`:
  spatial derivative commutation and the forward/backward Kolmogorov differential equations.

## References

- D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de Probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, 1985, pp. 177–206, DOI:10.1007/BFb0075847.
- V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs 62,
  American Mathematical Society, 1998, DOI:10.1090/surv/062.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2005, DOI:10.1090/surv/089.
- E. Nelson, *The free Markoff field*, Journal of Functional Analysis 12 (1973), 211–227,
  DOI:10.1016/0022-1236(73)90025-6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace Laplacian

namespace PaperLib.ProbabilityTheory

/-! ### Noise scale and Ornstein--Uhlenbeck generator -/

section SigmaAndGenerator

/-- Ornstein--Uhlenbeck noise scale `σ(t) = √(1 - exp (-2 * t))`. -/
def ouSigma (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-2 * t))

/-- Defining formula for `PaperLib.ProbabilityTheory.ouSigma`. -/
theorem ouSigma_def (t : ℝ) : ouSigma t = Real.sqrt (1 - Real.exp (-2 * t)) := by rfl

/-- At `t = 0`, `PaperLib.ProbabilityTheory.ouSigma 0 = 0`. -/
@[simp]
theorem ouSigma_zero : ouSigma 0 = 0 := by simp [ouSigma_def]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.ouSigma t` for all `t : ℝ`. -/
theorem ouSigma_nonneg (t : ℝ) : 0 ≤ ouSigma t := Real.sqrt_nonneg _

/-- Strict positivity of `PaperLib.ProbabilityTheory.ouSigma t` for `0 < t`. -/
theorem ouSigma_pos {t : ℝ} (ht : 0 < t) : 0 < ouSigma t := by
  rw [ouSigma_def]
  exact Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))

/-- Strict upper bound `ouSigma t < 1` for all `t : ℝ`. -/
theorem ouSigma_lt_one (t : ℝ) : ouSigma t < 1 := by
  rw [ouSigma_def]
  exact (Real.sqrt_lt' one_pos).2 (by linarith [Real.exp_pos (-2 * t)])

/-- Upper bound `ouSigma t ≤ 1` for all `t : ℝ`. -/
theorem ouSigma_le_one (t : ℝ) : ouSigma t ≤ 1 := (ouSigma_lt_one t).le

/-- Pythagorean identity `√(1 - ouSigma t ^ 2) = exp (-t)` for `0 ≤ t`. -/
theorem sqrt_one_sub_ouSigma_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 - ouSigma t ^ 2) = Real.exp (-t) := by
  have h1 : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  rw [ouSigma_def, Real.sq_sqrt h1]
  have h2 : 1 - (1 - Real.exp (-2 * t)) = (Real.exp (-t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2, Real.sqrt_sq (Real.exp_pos _).le]

/-- Variance composition identity for `ouSigma`:
`1 - (1 - ouSigma s ^ 2) * (1 - ouSigma t ^ 2) = ouSigma (s + t) ^ 2` for `s, t ≥ 0`. -/
theorem ouSigma_add_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 - (1 - ouSigma s ^ 2) * (1 - ouSigma t ^ 2) = ouSigma (s + t) ^ 2 := by
  have hs1 : 0 ≤ 1 - Real.exp (-2 * s) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hst1 : 0 ≤ 1 - Real.exp (-2 * (s + t)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  rw [ouSigma_def, ouSigma_def, ouSigma_def, Real.sq_sqrt hs1, Real.sq_sqrt ht1, Real.sq_sqrt hst1]
  have hmul : Real.exp (-2 * s) * Real.exp (-2 * t) = Real.exp (-2 * (s + t)) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Continuity of `PaperLib.ProbabilityTheory.ouSigma`. -/
@[fun_prop]
theorem continuous_ouSigma : Continuous ouSigma := by unfold ouSigma; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Infinitesimal generator `ℒ_OU f(x) = Δ f x - ⟪x, ∇ f x⟫_ℝ` of the multivariate
Ornstein--Uhlenbeck semigroup. -/
def ouGenerator (f : E → ℝ) (x : E) : ℝ := Δ f x - ⟪x, ∇ f x⟫_ℝ

/-- Defining formula for `PaperLib.ProbabilityTheory.ouGenerator`. -/
theorem ouGenerator_def (f : E → ℝ) :
    ouGenerator f = fun x ↦ Δ f x - ⟪x, ∇ f x⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ouGenerator`. -/
theorem ouGenerator_apply (f : E → ℝ) (x : E) :
    ouGenerator f x = Δ f x - ⟪x, ∇ f x⟫_ℝ := by rfl

/-- `PaperLib.ProbabilityTheory.ouGenerator` annihilates constant functions. -/
@[simp]
theorem ouGenerator_const (c : ℝ) (x : E) : ouGenerator (fun _ : E ↦ c) x = 0 := by
  rw [ouGenerator_apply, laplacian_const, Pi.zero_apply]
  have hgrad : ∇ (fun _ : E ↦ c) x = 0 := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, fderiv_const_apply,
      map_zero]
  simp [hgrad]

/-- Additivity of `PaperLib.ProbabilityTheory.ouGenerator` on `C^2` germs. -/
theorem ouGenerator_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ouGenerator (f + g) x = ouGenerator f x + ouGenerator g x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m := 1) (by norm_num)
  have hlap : Δ (f + g) x = Δ f x + Δ g x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
    have hev : fderiv ℝ (f + g) =ᶠ[nhds x] (fderiv ℝ f + fderiv ℝ g) := by
      filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hfy hgy
      exact fderiv_add (hfy.differentiableAt (by decide)) (hgy.differentiableAt (by decide))
    rw [hev.fderiv_eq, fderiv_add (hf1.differentiableAt (by decide))
      (hg1.differentiableAt (by decide)), map_add]
  rw [ouGenerator_apply, ouGenerator_apply, ouGenerator_apply, hlap,
    TauCeti.gradient_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    inner_add_right]
  ring

/-- Scalar linearity of `PaperLib.ProbabilityTheory.ouGenerator` on `C^2` germs. -/
theorem ouGenerator_smul (c : ℝ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ouGenerator (c • f) x = c * ouGenerator f x := by
  rw [ouGenerator_apply, ouGenerator_apply, laplacian_smul c hf,
    TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, inner_smul_right, smul_eq_mul]
  ring

end SigmaAndGenerator

/-! ### Private polynomial-moment and calculus helpers -/

section Helpers

private lemma ouPerturb_ouSigma_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ouPerturb (ouSigma t) (x, y) = Real.exp (-t) • x + ouSigma t • y := by
  rw [ouPerturb_def, sqrt_one_sub_ouSigma_sq ht]

private lemma ouSigma_mono {s t : ℝ} (hst : s ≤ t) : ouSigma s ≤ ouSigma t := by
  rw [ouSigma_def, ouSigma_def]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.2 (by linarith)) 1)

private lemma hasDerivAt_ouSigma {t : ℝ} (ht : 0 < t) :
    HasDerivAt ouSigma (Real.exp (-2 * t) / ouSigma t) t := by
  have hpos : 0 < 1 - Real.exp (-2 * t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert (hasDerivAt_const t (1 : ℝ)).sub (hmul.exp) using 1; ring
  change HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s))) _ t
  convert h1.sqrt hpos.ne' using 1
  rw [ouSigma_def]; ring

private lemma one_add_norm_ouAffine_pow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) (x y : E) (m : ℕ) :
    (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m ≤
      (1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  have harg : ‖Real.exp (-t) • x + ouSigma t • y‖ ≤ Real.exp (-t) * ‖x‖ + ‖y‖ := by
    calc ‖Real.exp (-t) • x + ouSigma t • y‖
        ≤ ‖Real.exp (-t) • x‖ + ‖ouSigma t • y‖ := norm_add_le _ _
      _ = Real.exp (-t) * ‖x‖ + ouSigma t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (ouSigma_nonneg t)]
      _ ≤ Real.exp (-t) * ‖x‖ + 1 * ‖y‖ := by gcongr; exact ouSigma_le_one t
      _ = Real.exp (-t) * ‖x‖ + ‖y‖ := by ring
  rw [← mul_pow]
  gcongr
  nlinarith [show (0 : ℝ) ≤ Real.exp (-t) * ‖x‖ by positivity, norm_nonneg y]

private lemma integrable_one_add_norm_pow_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ m) (stdGaussian E) := by
  obtain ⟨c, hc, hexp⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  have hbound : ∀ y : E, ‖(1 + ‖y‖) ^ m‖ ≤
      ((m.factorial : ℝ) * Real.exp c / (c / 2) ^ m) * Real.exp (c * ‖y‖ ^ 2) := by
    intro y
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
    have hlin : (c / 2) * (1 + ‖y‖) ≤ c * (1 + ‖y‖ ^ 2) := by
      have : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
      nlinarith
    have hpow : ((c / 2) * (1 + ‖y‖)) ^ m ≤
        (m.factorial : ℝ) * Real.exp (c * (1 + ‖y‖ ^ 2)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hlin m
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).1
        (Real.pow_div_factorial_le_exp (c * (1 + ‖y‖ ^ 2)) (by positivity) m)
      linarith
    rw [mul_pow, mul_add, mul_one, Real.exp_add] at hpow
    have hcpow : (0 : ℝ) < (c / 2) ^ m := pow_pos (half_pos hc) m
    rw [← le_div_iff₀' hcpow] at hpow
    convert hpow using 1; ring
  exact (hexp.const_mul _).mono' (by fun_prop) (Filter.Eventually.of_forall hbound)

private lemma integrable_of_polyGrowth_stdGaussian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {g : E → F}
    (hg : AEStronglyMeasurable g (stdGaussian E))
    {C : ℝ} {m : ℕ} (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m) :
    Integrable g (stdGaussian E) :=
  ((integrable_one_add_norm_pow_stdGaussian (E := E) m).const_mul C).mono' hg
    (Filter.Eventually.of_forall hC)

private lemma integrable_comp_ouAffine_of_polyGrowth {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (t : ℝ) (x : E) {g : E → F}
    (hg : AEStronglyMeasurable (fun y ↦ g (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E))
    {C : ℝ} {m : ℕ} (hC : ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun y ↦ g (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E) := by
  refine integrable_of_polyGrowth_stdGaussian hg
    (C := max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m) (m := m) fun y ↦ ?_
  calc ‖g (Real.exp (-t) • x + ouSigma t • y)‖
      ≤ C * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m := hC _
    _ ≤ max C 0 * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m)
    _ ≤ max C 0 * ((1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
        gcongr; exact one_add_norm_ouAffine_pow_le t x y m
    _ = max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m := by ring

private lemma polyGrowth_of_fderiv_polyGrowth {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ 1 g) {C : ℝ} {m : ℕ} (hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∀ z : E, ‖g z‖ ≤ (‖g 0‖ + max C 0) * (1 + ‖z‖) ^ (m + 1) := by
  intro z
  have hmvt : ‖g z - g 0‖ ≤ (max C 0 * (1 + ‖z‖) ^ m) * ‖z - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall (0 : E) ‖z‖)
      (fun w _ ↦ hg.differentiable one_ne_zero w) (fun w hw ↦ ?_) (convex_closedBall 0 ‖z‖)
      (Metric.mem_closedBall_self (norm_nonneg z)) (by simp [Metric.mem_closedBall])
    have hw_le : ‖w‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc ‖fderiv ℝ g w‖ ≤ C * (1 + ‖w‖) ^ m := hdg w
      _ ≤ max C 0 * (1 + ‖w‖) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m)
      _ ≤ max C 0 * (1 + ‖z‖) ^ m := by gcongr
  rw [sub_zero] at hmvt
  have htri : ‖g z‖ ≤ ‖g 0‖ + ‖g z - g 0‖ := by linarith [norm_sub_norm_le (g z) (g 0)]
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (m + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
  have h2 : (1 + ‖z‖) ^ m * ‖z‖ ≤ (1 + ‖z‖) ^ (m + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖) m]
  nlinarith [le_max_right C 0, norm_nonneg (g 0)]

private lemma norm_fderiv_fderiv_le_norm_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (z : E) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h := (iteratedFDeriv ℝ 2 f z).le_opNorm ![v, w]
  rw [iteratedFDeriv_two_apply] at h
  simpa [Fin.prod_univ_two, mul_assoc] using h

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      clear ih ha hfa hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hfs b (Finset.mem_insert_self b t)).add
          (iht fun j hj ↦ hfs j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hsum, ih hfs]

private lemma hasFDerivAt_integral_ouAffine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) {g : E → F}
    (hg : ContDiff ℝ 1 g) {C : ℝ} {m : ℕ}
    (hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasFDerivAt (fun z ↦ ∫ y, g (Real.exp (-t) • z + ouSigma t • y) ∂stdGaussian E)
      (Real.exp (-t) • ∫ y, fderiv ℝ g (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) x := by
  rw [← integral_smul (Real.exp (-t))]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball x 1)
    (F := fun z y ↦ g (Real.exp (-t) • z + ouSigma t • y))
    (F' := fun z y ↦ Real.exp (-t) • fderiv ℝ g (Real.exp (-t) • z + ouSigma t • y))
    (bound := fun y : E ↦
      Real.exp (-t) * max C 0 * (1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m)
    (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦
      (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact integrable_comp_ouAffine_of_polyGrowth t x
      (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
      (polyGrowth_of_fderiv_polyGrowth hg hdg)
  · have haff : Continuous (fun y : E ↦ Real.exp (-t) • x + ouSigma t • y) := by fun_prop
    exact (((hg.continuous_fderiv one_ne_zero).comp haff).const_smul
      (Real.exp (-t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
      have hdist : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [norm_sub_norm_le z x]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t) * ‖fderiv ℝ g (Real.exp (-t) • z + ouSigma t • y)‖
        ≤ Real.exp (-t) * (C * (1 + ‖Real.exp (-t) • z + ouSigma t • y‖) ^ m) :=
          mul_le_mul_of_nonneg_left (hdg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-t) * (max C 0 * (1 + ‖Real.exp (-t) • z + ouSigma t • y‖) ^ m) := by
          gcongr; exact le_max_left C 0
      _ ≤ Real.exp (-t) * (max C 0 * ((1 + Real.exp (-t) * ‖z‖) ^ m * (1 + ‖y‖) ^ m)) := by
          gcongr; exact one_add_norm_ouAffine_pow_le t z y m
      _ ≤ Real.exp (-t) * (max C 0 * ((1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m)) := by
          gcongr
      _ = Real.exp (-t) * max C 0 * (1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m := by ring
  · exact (integrable_one_add_norm_pow_stdGaussian (E := E) m).const_mul _
  · refine Filter.Eventually.of_forall fun y z _ ↦ ?_
    have haff : HasFDerivAt (fun w : E ↦ Real.exp (-t) • w + ouSigma t • y)
        (Real.exp (-t) • ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id z).const_smul (Real.exp (-t))).add_const (ouSigma t • y)
    have hcomp := (hg.differentiable one_ne_zero _).hasFDerivAt.comp z haff
    have heq : (fderiv ℝ g (Real.exp (-t) • z + ouSigma t • y)).comp
        (Real.exp (-t) • ContinuousLinearMap.id ℝ E) =
        Real.exp (-t) • fderiv ℝ g (Real.exp (-t) • z + ouSigma t • y) := by ext v; simp
    simpa only [Function.comp_def, heq] using hcomp

end Helpers

/-! ### Algebraic, order, Lipschitz, continuity, and duality properties -/

section BasicMehler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Scalar multiplication commutes with `stdGaussianMehler`. -/
theorem stdGaussianMehler_smul (t c : ℝ) (f : E → ℝ) (x : E) :
    stdGaussianMehler t (c • f) x = c * stdGaussianMehler t f x := by
  change stdGaussianMehler t (fun z ↦ c * f z) x = c * stdGaussianMehler t f x
  exact stdGaussianMehler_const_mul t c f x

/-- Subtraction commutes with `stdGaussianMehler` when both kernel sections are integrable. -/
theorem stdGaussianMehler_sub (t : ℝ) (x : E) {f g : E → ℝ}
    (hf : Integrable (fun y ↦ f (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E))
    (hg : Integrable (fun y ↦ g (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E)) :
    stdGaussianMehler t (fun z ↦ f z - g z) x =
      stdGaussianMehler t f x - stdGaussianMehler t g x := by
  simpa only [stdGaussianMehler_def, ouSigma_def] using integral_sub hf hg

/-- Pointwise monotonicity of `stdGaussianMehler`. -/
theorem stdGaussianMehler_mono (t : ℝ) (x : E) {f g : E → ℝ}
    (hf : Integrable (fun y ↦ f (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E))
    (hg : Integrable (fun y ↦ g (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E))
    (hfg : ∀ z, f z ≤ g z) :
    stdGaussianMehler t f x ≤ stdGaussianMehler t g x := by
  simpa only [stdGaussianMehler_def, ouSigma_def] using integral_mono hf hg (fun _ ↦ hfg _)

/-- Triangle inequality `|P_t f(x)| ≤ P_t(|f|)(x)` for `stdGaussianMehler`. -/
theorem abs_stdGaussianMehler_le (t : ℝ) (f : E → ℝ) (x : E) :
    |stdGaussianMehler t f x| ≤ stdGaussianMehler t (fun z ↦ |f z|) x := by
  simpa only [stdGaussianMehler_def, Real.norm_eq_abs] using
    norm_integral_le_integral_norm
      (fun y ↦ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))

section BorelBasic

variable [BorelSpace E]

/-- Lipschitz contraction of `stdGaussianMehler`: if `f` is `K`-Lipschitz, then
`stdGaussianMehler t f` is `(exp (-t) * K)`-Lipschitz for every `t : ℝ`. -/
theorem lipschitzWith_stdGaussianMehler (t : ℝ) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith ((Real.exp (-t)).toNNReal * K) (stdGaussianMehler t f) := by
  have hmem : ∀ x : E, Integrable
      (fun y ↦ f (Real.exp (-t) • x + ouSigma t • y)) (stdGaussian E) := fun x ↦ by
    refine integrable_of_polyGrowth_stdGaussian
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (C := |f (Real.exp (-t) • x)| + (K : ℝ) * ouSigma t) (m := 1) fun y ↦ ?_
    have hlip := hf.norm_sub_le (Real.exp (-t) • x + ouSigma t • y) (Real.exp (-t) • x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ouSigma_nonneg t),
      Real.norm_eq_abs] at hlip
    have htri := norm_sub_norm_le (f (Real.exp (-t) • x + ouSigma t • y)) (f (Real.exp (-t) • x))
    simp only [Real.norm_eq_abs] at htri ⊢
    rw [pow_one]
    nlinarith [abs_nonneg (f (Real.exp (-t) • x)), norm_nonneg y,
      mul_nonneg K.coe_nonneg (ouSigma_nonneg t)]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  have hsub : stdGaussianMehler t f x - stdGaussianMehler t f x' =
      ∫ y, (f (Real.exp (-t) • x + ouSigma t • y) -
        f (Real.exp (-t) • x' + ouSigma t • y)) ∂stdGaussian E := by
    rw [stdGaussianMehler_def, stdGaussianMehler_def]; simp_rw [← ouSigma_def]
    exact (integral_sub (hmem x) (hmem x')).symm
  rw [Real.dist_eq, hsub]
  have hle : |∫ y, (f (Real.exp (-t) • x + ouSigma t • y) -
      f (Real.exp (-t) • x' + ouSigma t • y)) ∂stdGaussian E| ≤
      ∫ y, (Real.exp (-t) * (K : ℝ) * dist x x') ∂stdGaussian E := by
    calc |∫ y, (f (Real.exp (-t) • x + ouSigma t • y) -
            f (Real.exp (-t) • x' + ouSigma t • y)) ∂stdGaussian E|
        ≤ ∫ y, |f (Real.exp (-t) • x + ouSigma t • y) -
            f (Real.exp (-t) • x' + ouSigma t • y)| ∂stdGaussian E := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y ↦ f (Real.exp (-t) • x + ouSigma t • y) -
              f (Real.exp (-t) • x' + ouSigma t • y))
      _ ≤ ∫ y, (Real.exp (-t) * (K : ℝ) * dist x x') ∂stdGaussian E := by
          refine integral_mono ((hmem x).sub (hmem x')).norm (integrable_const _) fun y ↦ ?_
          have hlip := hf.dist_le_mul (Real.exp (-t) • x + ouSigma t • y)
            (Real.exp (-t) • x' + ouSigma t • y)
          rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm] at hlip
          linarith
  rw [integral_const, probReal_univ, one_smul] at hle
  simpa [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc] using hle

/-- Continuity of `stdGaussianMehler t f` for continuous functions of polynomial growth. -/
theorem continuous_stdGaussianMehler_of_polyGrowth (t : ℝ) {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} {m : ℕ} (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ m) :
    Continuous (stdGaussianMehler t f) := by
  have hfun : stdGaussianMehler t f =
      fun x ↦ ∫ y, f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E :=
    funext fun x ↦ by rw [stdGaussianMehler_def, ouSigma_def]
  rw [hfun, continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated
      (bound := fun y : E ↦ max C 0 * (1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m)
      ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦ (hf.comp (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.mono (Metric.ball_mem_nhds x one_pos) fun z hz ↦
      Filter.Eventually.of_forall fun y ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
      have hdist : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [norm_sub_norm_le z x]
    calc ‖f (Real.exp (-t) • z + ouSigma t • y)‖
        ≤ C * (1 + ‖Real.exp (-t) • z + ouSigma t • y‖) ^ m := hC _
      _ ≤ max C 0 * (1 + ‖Real.exp (-t) • z + ouSigma t • y‖) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m)
      _ ≤ max C 0 * ((1 + Real.exp (-t) * ‖z‖) ^ m * (1 + ‖y‖) ^ m) := by
          gcongr; exact one_add_norm_ouAffine_pow_le t z y m
      _ ≤ max C 0 * ((1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m) := by gcongr
      _ = max C 0 * (1 + Real.exp (-t) * (‖x‖ + 1)) ^ m * (1 + ‖y‖) ^ m := by ring
  · exact (integrable_one_add_norm_pow_stdGaussian (E := E) m).const_mul _
  · exact Filter.Eventually.of_forall fun y ↦ (hf.comp (by fun_prop)).continuousAt

/-- Continuity of `stdGaussianMehler t f` for bounded continuous functions `f`. -/
theorem continuous_stdGaussianMehler_of_bounded (t : ℝ) {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) : Continuous (stdGaussianMehler t f) :=
  continuous_stdGaussianMehler_of_polyGrowth t hf (C := C) (m := 0) (by simpa using hC)

/-- **Forward-channel duality**: for any finite Borel measure `P` on `E`, `0 ≤ t`, and
`ouLaw P (ouSigma t)`-integrable function `f`,
`∫ u, f u ∂ouLaw P (ouSigma t) = ∫ x, stdGaussianMehler t f x ∂P`. -/
theorem integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler (P : Measure E) [IsFiniteMeasure P]
    {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : Integrable f (ouLaw P (ouSigma t))) :
    ∫ u, f u ∂ouLaw P (ouSigma t) = ∫ x, stdGaussianMehler t f x ∂P := by
  have hmeas : AEMeasurable (ouPerturb (E := E) (ouSigma t)) (P.prod (stdGaussian E)) :=
    (measurable_ouPerturb (ouSigma t)).aemeasurable
  have hint_prod : Integrable (fun p : E × E ↦ f (ouPerturb (ouSigma t) p))
      (P.prod (stdGaussian E)) := by rw [ouLaw_def] at hf; exact hf.comp_aemeasurable hmeas
  rw [ouLaw_def, integral_map hmeas (by rw [← ouLaw_def]; exact hf.aestronglyMeasurable),
    integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp_rw [ouPerturb_ouSigma_eq ht, stdGaussianMehler_def, ouSigma_def]

end BorelBasic

end BasicMehler

/-! ### Gaussian invariance, semigroup composition law, symmetry, and $L^2$ contraction -/

section SemigroupAndL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian invariance**: for `0 ≤ t` and `f ∈ L¹(stdGaussian E)`,
`∫ x, stdGaussianMehler t f x ∂stdGaussian E = ∫ y, f y ∂stdGaussian E`. -/
theorem integral_stdGaussianMehler_eq {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    ∫ x, stdGaussianMehler t f x ∂stdGaussian E = ∫ y, f y ∂stdGaussian E := by
  have hlaw : ouLaw (stdGaussian E) (ouSigma t) = stdGaussian E :=
    ouLaw_stdGaussian (ouSigma_nonneg t) (ouSigma_le_one t)
  rw [← integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler (stdGaussian E) ht (hlaw.symm ▸ hf),
    hlaw]

private theorem stdGaussianMehler_add_of_integrable {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : E → ℝ} {x : E}
    (hf : Integrable f (ouLaw (Measure.dirac x) (ouSigma (s + t)))) :
    stdGaussianMehler (s + t) f x = stdGaussianMehler s (stdGaussianMehler t f) x := by
  have hcomp : ouLaw (ouLaw (Measure.dirac x) (ouSigma s)) (ouSigma t) =
      ouLaw (Measure.dirac x) (ouSigma (s + t)) := by
    rw [ouLaw_ouLaw (Measure.dirac x) (ouSigma_nonneg s) (ouSigma_le_one s)
      (ouSigma_nonneg t) (ouSigma_le_one t), ouSigma_add_sq hs ht,
      Real.sqrt_sq (ouSigma_nonneg (s + t))]
  have hf_comp : Integrable f (ouLaw (ouLaw (Measure.dirac x) (ouSigma s)) (ouSigma t)) :=
    hcomp.symm ▸ hf
  have h_inner_int : Integrable (stdGaussianMehler t f) (ouLaw (Measure.dirac x) (ouSigma s)) := by
    have hprod : Integrable (fun p : E × E ↦ f (ouPerturb (ouSigma t) p))
        ((ouLaw (Measure.dirac x) (ouSigma s)).prod (stdGaussian E)) := by
      rw [ouLaw_def] at hf_comp
      exact hf_comp.comp_aemeasurable (measurable_ouPerturb (ouSigma t)).aemeasurable
    have hfun : (fun u : E ↦ ∫ y, f (ouPerturb (ouSigma t) (u, y)) ∂stdGaussian E) =
        stdGaussianMehler t f := by
      ext u; simp_rw [ouPerturb_ouSigma_eq ht, stdGaussianMehler_def, ouSigma_def]
    have hleft := hprod.integral_prod_left
    rwa [hfun] at hleft
  have h1 : ∫ u, f u ∂ouLaw (Measure.dirac x) (ouSigma (s + t)) =
      stdGaussianMehler (s + t) f x := by
    rw [integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler (Measure.dirac x)
      (add_nonneg hs ht) hf, integral_dirac]
  have h2 : ∫ u, f u ∂ouLaw (ouLaw (Measure.dirac x) (ouSigma s)) (ouSigma t) =
      stdGaussianMehler s (stdGaussianMehler t f) x := by
    rw [integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler _ ht hf_comp,
      integral_ouLaw_ouSigma_eq_integral_stdGaussianMehler _ hs h_inner_int, integral_dirac]
  rw [← h1, ← hcomp, h2]

/-- **Semigroup composition law**: for `s, t ≥ 0` and bounded measurable `f`,
`stdGaussianMehler (s + t) f x = stdGaussianMehler s (stdGaussianMehler t f) x`. -/
theorem stdGaussianMehler_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : E → ℝ}
    (hfm : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (x : E) :
    stdGaussianMehler (s + t) f x = stdGaussianMehler s (stdGaussianMehler t f) x :=
  stdGaussianMehler_add_of_integrable hs ht
    (Integrable.of_bound hfm.aestronglyMeasurable C (Filter.Eventually.of_forall hC))

/-- Semigroup composition law for measurable functions of polynomial growth. -/
theorem stdGaussianMehler_add_of_polyGrowth {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : E → ℝ}
    (hfm : Measurable f) {C : ℝ} {m : ℕ} (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ m) (x : E) :
    stdGaussianMehler (s + t) f x = stdGaussianMehler s (stdGaussianMehler t f) x := by
  refine stdGaussianMehler_add_of_integrable hs ht ?_
  have hlaw : ouLaw (Measure.dirac x) (ouSigma (s + t)) =
      (stdGaussian E).map (fun y ↦ Real.exp (-(s + t)) • x + ouSigma (s + t) • y) := by
    rw [ouLaw_def]
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (measurable_ouPerturb _) hS,
      Measure.map_apply (by fun_prop) hS, Measure.prod_apply (measurable_ouPerturb _ hS),
      lintegral_dirac]
    congr 1; ext y; simp [Set.mem_preimage, ouPerturb_ouSigma_eq (add_nonneg hs ht)]
  rw [hlaw, integrable_map_measure hfm.aestronglyMeasurable (by fun_prop)]
  exact integrable_comp_ouAffine_of_polyGrowth (s + t) x
    (hfm.comp (by fun_prop)).aestronglyMeasurable hC

private lemma map_swap_jointOU_eq {t : ℝ} (ht : 0 ≤ t) :
    let Ψ : E × E →L[ℝ] E × E :=
      (ContinuousLinearMap.fst ℝ E E).prod
        (Real.exp (-t) • ContinuousLinearMap.fst ℝ E E +
          ouSigma t • ContinuousLinearMap.snd ℝ E E)
    (((stdGaussian E).prod (stdGaussian E)).map Ψ).map Prod.swap =
      ((stdGaussian E).prod (stdGaussian E)).map Ψ := by
  intro Ψ
  let S : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  have hS_fun : (S : E × E → E × E) = Prod.swap := by ext ⟨x, y⟩ <;> rfl
  have hsq : Real.exp (-t) ^ 2 + ouSigma t ^ 2 = 1 := by
    have h1 : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    rw [ouSigma_def, Real.sq_sqrt h1, ← Real.exp_nat_mul]; ring_nf
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [← hS_fun, charFunDual_map, charFunDual_map, charFunDual_map, charFunDual_prod,
    charFunDual_prod]
  let L₁ : StrongDual ℝ E := L.comp (.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (.inr ℝ E E)
  have hL_split : ∀ a b : E, L (a, b) = L₁ a + L₂ b := fun a b ↦ by
    have hpair : (a, b) = (a, (0 : E)) + ((0 : E), b) := by simp
    rw [hpair, map_add]; rfl
  have hA1 : ((L.comp S).comp Ψ).comp (.inl ℝ E E) = L₂ + Real.exp (-t) • L₁ := by
    ext x; change L (Real.exp (-t) • x + ouSigma t • (0 : E), x) = L₂ x + Real.exp (-t) * L₁ x
    rw [smul_zero, add_zero, hL_split, map_smul, smul_eq_mul, add_comm]
  have hA2 : ((L.comp S).comp Ψ).comp (.inr ℝ E E) = ouSigma t • L₁ := by
    ext y; change L (Real.exp (-t) • (0 : E) + ouSigma t • y, 0) = ouSigma t * L₁ y
    rw [smul_zero, zero_add, hL_split, map_zero, add_zero, map_smul, smul_eq_mul]
  have hB1 : (L.comp Ψ).comp (.inl ℝ E E) = L₁ + Real.exp (-t) • L₂ := by
    ext x; change L (x, Real.exp (-t) • x + ouSigma t • (0 : E)) = L₁ x + Real.exp (-t) * L₂ x
    rw [smul_zero, add_zero, hL_split, map_smul, smul_eq_mul]
  have hB2 : (L.comp Ψ).comp (.inr ℝ E E) = ouSigma t • L₂ := by
    ext y; change L (0, Real.exp (-t) • (0 : E) + ouSigma t • y) = ouSigma t * L₂ y
    rw [smul_zero, zero_add, hL_split, map_zero, zero_add, map_smul, smul_eq_mul]
  have hnorm : ∀ u v : StrongDual ℝ E, ‖u + Real.exp (-t) • v‖ ^ 2 + ‖ouSigma t • v‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * Real.exp (-t) * ⟪(toDual ℝ E).symm u, (toDual ℝ E).symm v⟫_ℝ + ‖v‖ ^ 2 := by
    intro u v
    have h1 : ‖u + Real.exp (-t) • v‖ ^ 2 =
        ‖(toDual ℝ E).symm u + Real.exp (-t) • (toDual ℝ E).symm v‖ ^ 2 := by
      rw [← map_smul, ← map_add, LinearIsometryEquiv.norm_map]
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (ouSigma_nonneg t), inner_smul_right,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    linear_combination ‖v‖ ^ 2 * hsq
  rw [hA1, hA2, hB1, hB2, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; norm_cast
  have h1 := hnorm L₂ L₁
  have h2 := hnorm L₁ L₂
  rw [real_inner_comm] at h1
  linarith

/-- **$L^2(\gamma)$ symmetry (self-adjointness)** of the Ornstein--Uhlenbeck semigroup: for
`0 ≤ t` and `f, g ∈ L²(stdGaussian E)`,
`∫ x, g x * stdGaussianMehler t f x ∂stdGaussian E =
 ∫ x, f x * stdGaussianMehler t g x ∂stdGaussian E`. -/
theorem integral_mul_stdGaussianMehler_comm {t : ℝ} (ht : 0 ≤ t) {f g : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) (hg : MemLp g 2 (stdGaussian E)) :
    ∫ x, g x * stdGaussianMehler t f x ∂stdGaussian E =
      ∫ x, f x * stdGaussianMehler t g x ∂stdGaussian E := by
  let Ψ : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod
      (Real.exp (-t) • ContinuousLinearMap.fst ℝ E E +
        ouSigma t • ContinuousLinearMap.snd ℝ E E)
  let ν : Measure (E × E) := ((stdGaussian E).prod (stdGaussian E)).map Ψ
  have hswap : ν.map Prod.swap = ν := map_swap_jointOU_eq ht
  have hfst : MeasurePreserving Prod.fst ν (stdGaussian E) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst Ψ.continuous.measurable]
    have : Prod.fst ∘ (Ψ : E × E → E × E) = Prod.fst := by ext ⟨x, y⟩; rfl
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : MeasurePreserving Prod.snd ν (stdGaussian E) := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd Ψ.continuous.measurable]
    have : Prod.snd ∘ (Ψ : E × E → E × E) = ouPerturb (ouSigma t) := by
      ext ⟨x, y⟩; exact (ouPerturb_ouSigma_eq ht x y).symm
    rw [this, ← ouLaw_def, ouLaw_stdGaussian (ouSigma_nonneg t) (ouSigma_le_one t)]
  have h_eval : ∀ {u v : E → ℝ}, MemLp u 2 (stdGaussian E) → MemLp v 2 (stdGaussian E) →
      ∫ p : E × E, v p.1 * u p.2 ∂ν =
        ∫ x, v x * stdGaussianMehler t u x ∂stdGaussian E := by
    intro u v hu hv
    have hmul_ν : Integrable (fun p : E × E ↦ v p.1 * u p.2) ν :=
      (hv.comp_measurePreserving hfst).integrable_mul (hu.comp_measurePreserving hsnd)
    have hmul_prod : Integrable (fun p : E × E ↦ v p.1 * u (Real.exp (-t) • p.1 + ouSigma t • p.2))
        ((stdGaussian E).prod (stdGaussian E)) := by
      have hcomp := hmul_ν.comp_aemeasurable Ψ.continuous.measurable.aemeasurable
      have hEq : (fun p : E × E ↦ v p.1 * u p.2) ∘ (Ψ : E × E → E × E) =
          fun p : E × E ↦ v p.1 * u (Real.exp (-t) • p.1 + ouSigma t • p.2) := by
        ext ⟨x, y⟩; rfl
      rwa [hEq] at hcomp
    rw [integral_map Ψ.continuous.measurable.aemeasurable hmul_ν.aestronglyMeasurable]
    change ∫ p : E × E, v p.1 * u (Real.exp (-t) • p.1 + ouSigma t • p.2)
        ∂((stdGaussian E).prod (stdGaussian E)) = _
    rw [integral_prod _ hmul_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [integral_const_mul, stdGaussianMehler_def, ouSigma_def]
  rw [← h_eval hf hg, ← h_eval hg hf]
  have hmul_ν : Integrable (fun p : E × E ↦ g p.1 * f p.2) ν :=
    (hg.comp_measurePreserving hfst).integrable_mul (hf.comp_measurePreserving hsnd)
  conv_lhs => rw [← hswap]
  rw [integral_map measurable_swap.aemeasurable (hswap.symm ▸ hmul_ν.aestronglyMeasurable)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- $L^2(\gamma)$ symmetry of `stdGaussianMehler` specialized to bounded measurable functions. -/
theorem integral_mul_stdGaussianMehler_comm_of_bounded {t : ℝ} (ht : 0 ≤ t) {f g : E → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) {Cf Cg : ℝ}
    (hCf : ∀ z, ‖f z‖ ≤ Cf) (hCg : ∀ z, ‖g z‖ ≤ Cg) :
    ∫ x, g x * stdGaussianMehler t f x ∂stdGaussian E =
      ∫ x, f x * stdGaussianMehler t g x ∂stdGaussian E :=
  integral_mul_stdGaussianMehler_comm ht
    (MemLp.of_bound hfm.aestronglyMeasurable Cf (Filter.Eventually.of_forall hCf))
    (MemLp.of_bound hgm.aestronglyMeasurable Cg (Filter.Eventually.of_forall hCg))

omit [BorelSpace E] in
private lemma sq_integral_le_integral_sq_of_memLp {h : E → ℝ}
    (hh : MemLp h 2 (stdGaussian E)) :
    (∫ y, h y ∂stdGaussian E) ^ 2 ≤ ∫ y, h y ^ 2 ∂stdGaussian E := by
  have h1 : Integrable h (stdGaussian E) := hh.integrable one_le_two
  have h2 : Integrable (fun y ↦ h y ^ 2) (stdGaussian E) := hh.integrable_sq
  let m : ℝ := ∫ y, h y ∂stdGaussian E
  have hnn : 0 ≤ ∫ y, (h y - m) ^ 2 ∂stdGaussian E := integral_nonneg fun y ↦ sq_nonneg _
  have hsub : (fun y ↦ (h y - m) ^ 2) = fun y ↦ (h y ^ 2 - (2 * m) * h y) + m ^ 2 := by
    ext y; ring
  have h12 : Integrable (fun y ↦ h y ^ 2 - (2 * m) * h y) (stdGaussian E) :=
    h2.sub (h1.const_mul (2 * m))
  have hexp : ∫ y, (h y - m) ^ 2 ∂stdGaussian E = (∫ y, h y ^ 2 ∂stdGaussian E) - m ^ 2 := by
    rw [hsub, integral_add h12 (integrable_const (m ^ 2)),
      integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    dsimp only [m]; ring
  linarith

private lemma integrable_mehler_prod_of_integrable {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    Integrable (fun p : E × E ↦ f (Real.exp (-t) • p.1 + ouSigma t • p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hlaw : ouLaw (stdGaussian E) (ouSigma t) = stdGaussian E :=
    ouLaw_stdGaussian (ouSigma_nonneg t) (ouSigma_le_one t)
  have hf' : Integrable f (ouLaw (stdGaussian E) (ouSigma t)) := hlaw.symm ▸ hf
  rw [ouLaw_def] at hf'
  have hcomp := hf'.comp_aemeasurable (measurable_ouPerturb (ouSigma t)).aemeasurable
  have hEq : f ∘ ouPerturb (ouSigma t) =
      fun p : E × E ↦ f (Real.exp (-t) • p.1 + ouSigma t • p.2) := by
    ext ⟨x, y⟩; exact congrArg f (ouPerturb_ouSigma_eq ht x y)
  rwa [hEq] at hcomp

private lemma memLp_and_ae_sq_stdGaussianMehler_le {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) :
    AEStronglyMeasurable (stdGaussianMehler t f) (stdGaussian E) ∧
      Integrable (stdGaussianMehler t (fun z ↦ f z ^ 2)) (stdGaussian E) ∧
      ∀ᵐ x ∂stdGaussian E,
        stdGaussianMehler t f x ^ 2 ≤ stdGaussianMehler t (fun z ↦ f z ^ 2) x := by
  have hprod1 := integrable_mehler_prod_of_integrable ht (hf.integrable one_le_two)
  have hprod2 := integrable_mehler_prod_of_integrable ht hf.integrable_sq
  have hmeas : AEStronglyMeasurable (stdGaussianMehler t f) (stdGaussian E) := by
    have hfun : (fun x ↦ ∫ y, f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) =
        stdGaussianMehler t f := by ext x; rw [stdGaussianMehler_def, ouSigma_def]
    rw [← hfun]; exact hprod1.aestronglyMeasurable.integral_prod_right'
  have hint_sq_dom : Integrable (stdGaussianMehler t (fun z ↦ f z ^ 2)) (stdGaussian E) := by
    have hfun : (fun x ↦ ∫ y, f (Real.exp (-t) • x + ouSigma t • y) ^ 2 ∂stdGaussian E) =
        stdGaussianMehler t (fun z ↦ f z ^ 2) := by ext x; rw [stdGaussianMehler_def, ouSigma_def]
    rw [← hfun]; exact hprod2.integral_prod_left
  refine ⟨hmeas, hint_sq_dom, ?_⟩
  filter_upwards [hprod1.prod_right_ae, hprod2.prod_right_ae] with x hx1 hx2
  have hmem : MemLp (fun y ↦ f (Real.exp (-t) • x + ouSigma t • y)) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq hx1.aestronglyMeasurable).2 hx2
  simpa only [stdGaussianMehler_def, ouSigma_def] using sq_integral_le_integral_sq_of_memLp hmem

/-- **$L^2(\gamma)$ preservation**: for `0 ≤ t` and `f ∈ L²(stdGaussian E)`,
`stdGaussianMehler t f ∈ L²(stdGaussian E)`. -/
theorem memLp_stdGaussianMehler {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) :
    MemLp (stdGaussianMehler t f) 2 (stdGaussian E) := by
  obtain ⟨hmeas, hint_sq_dom, hae⟩ := memLp_and_ae_sq_stdGaussianMehler_le ht hf
  refine (memLp_two_iff_integrable_sq hmeas).2 (hint_sq_dom.mono' (hmeas.pow 2) ?_)
  filter_upwards [hae] with x hx
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- **$L^2(\gamma)$ contraction**: for `0 ≤ t` and `f ∈ L²(stdGaussian E)`,
`∫ x, (stdGaussianMehler t f x) ^ 2 ∂stdGaussian E ≤ ∫ y, f y ^ 2 ∂stdGaussian E`. -/
theorem integral_stdGaussianMehler_sq_le {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) :
    ∫ x, stdGaussianMehler t f x ^ 2 ∂stdGaussian E ≤
      ∫ y, f y ^ 2 ∂stdGaussian E := by
  obtain ⟨_, hint_sq_dom, hae⟩ := memLp_and_ae_sq_stdGaussianMehler_le ht hf
  calc ∫ x, stdGaussianMehler t f x ^ 2 ∂stdGaussian E
      ≤ ∫ x, stdGaussianMehler t (fun z ↦ f z ^ 2) x ∂stdGaussian E :=
        integral_mono_ae (memLp_stdGaussianMehler ht hf).integrable_sq hint_sq_dom hae
    _ = ∫ y, f y ^ 2 ∂stdGaussian E := integral_stdGaussianMehler_eq ht hf.integrable_sq

end SemigroupAndL2

/-! ### Spatial derivative commutation and Kolmogorov differential equation -/

section DerivativeAndKolmogorov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spatial Fréchet derivative commutation**: for `f ∈ C¹(E)` with polynomially bounded
derivative, `stdGaussianMehler t f` is Fréchet-differentiable at every `x : E` with derivative
`exp (-t) • ∫ y, fderiv ℝ f (exp (-t) • x + ouSigma t • y) ∂stdGaussian E`. -/
theorem hasFDerivAt_stdGaussianMehler (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasFDerivAt (stdGaussianMehler t f)
      (Real.exp (-t) • ∫ y, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) x := by
  have hfun : stdGaussianMehler t f =
      fun z ↦ ∫ y, f (Real.exp (-t) • z + ouSigma t • y) ∂stdGaussian E :=
    funext fun z ↦ by rw [stdGaussianMehler_def, ouSigma_def]
  rw [hfun]
  exact hasFDerivAt_integral_ouAffine t hf hdf x

/-- Explicit Fréchet derivative formula for `stdGaussianMehler t f`. -/
theorem fderiv_stdGaussianMehler (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    fderiv ℝ (stdGaussianMehler t f) x =
      Real.exp (-t) • ∫ y, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E :=
  (hasFDerivAt_stdGaussianMehler t hf hdf x).fderiv

/-- **Spatial gradient commutation**: for `f ∈ C¹(E)` with polynomially bounded derivative,
`∇ (stdGaussianMehler t f) x = exp (-t) • ∫ y, ∇ f (exp (-t) • x + ouSigma t • y) ∂stdGaussian E`.
-/
theorem hasGradientAt_stdGaussianMehler_of_polyGrowth (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasGradientAt (stdGaussianMehler t f)
      (Real.exp (-t) • ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hint_grad : Integrable (fun y ↦ ∇ f (Real.exp (-t) • x + ouSigma t • y))
      (stdGaussian E) :=
    integrable_comp_ouAffine_of_polyGrowth t x
      ((hf.continuous_gradient one_ne_zero).comp (by fun_prop)).aestronglyMeasurable
      (fun z ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdf z)
  have hdual : (toDual ℝ E) (Real.exp (-t) •
        ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) =
      Real.exp (-t) • ∫ y, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E := by
    rw [map_smul]; congr 1
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (toDual ℝ E).toContinuousLinearMap hint_grad
    change (toDual ℝ E).toContinuousLinearMap _ = _
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change (toDual ℝ E) (∇ f _) = fderiv ℝ f _
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hdual]
  exact hasFDerivAt_stdGaussianMehler t hf hdf x

/-- Explicit gradient formula for `stdGaussianMehler t f`. -/
theorem gradient_stdGaussianMehler_of_polyGrowth (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    ∇ (stdGaussianMehler t f) x =
      Real.exp (-t) • ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E :=
  (hasGradientAt_stdGaussianMehler_of_polyGrowth t hf hdf x).gradient

private lemma laplacian_stdGaussianMehler (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hd2f : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    Δ (stdGaussianMehler t f) x =
      Real.exp (-2 * t) * ∫ y, Δ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hfd_fun : fderiv ℝ (stdGaussianMehler t f) = fun z ↦
      Real.exp (-t) • ∫ y, fderiv ℝ f (Real.exp (-t) • z + ouSigma t • y) ∂stdGaussian E :=
    funext fun z ↦ fderiv_stdGaussianMehler t hf1 hdf z
  have hhd_bound : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C * (1 + ‖z‖) ^ m := fun z ↦
    (norm_fderiv_fderiv_le_norm_iteratedFDeriv_two f z).trans (hd2f z)
  have hhd_int : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y))
      (stdGaussian E) :=
    integrable_comp_ouAffine_of_polyGrowth t x
      ((hf'.continuous_fderiv one_ne_zero).comp (by fun_prop)).aestronglyMeasurable hhd_bound
  have hhas2_smul : HasFDerivAt (fderiv ℝ (stdGaussianMehler t f))
      (Real.exp (-2 * t) • ∫ y, fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y)
        ∂stdGaussian E) x := by
    rw [hfd_fun]
    have hsm := (hasFDerivAt_integral_ouAffine t hf' hhd_bound x).const_smul (Real.exp (-t))
    rw [smul_smul, ← Real.exp_add] at hsm
    have h2t : -t + -t = -2 * t := by ring
    rwa [h2t] at hsm
  rw [TauCeti.laplacian_eq_traceL, hhas2_smul.fderiv, map_smul, smul_eq_mul,
    ← ContinuousLinearMap.integral_comp_comm TauCeti.traceL hhd_int]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    (TauCeti.laplacian_eq_traceL f _).symm)

private lemma stdGaussian_eq_withDensity_density :
    stdGaussian E = volume.withDensity (fun u : E ↦
      ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2))) := by
  have h := ouLaw_eq_withDensity (stdGaussian E) one_pos
  rw [ouLaw_one] at h
  simpa only [ouSmoothedPDF_sigma_one] using h

private lemma integral_smul_id_eq_integral_gradient_stdGaussian {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {C : ℝ} {m : ℕ}
    (hg_bound : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hdg_bound : ∀ y, ‖fderiv ℝ g y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∫ y, g y • y ∂stdGaussian E = ∫ y, ∇ g y ∂stdGaussian E := by
  let c₀ : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let ρ : E → ℝ := fun y ↦ c₀ * Real.exp (-‖y‖ ^ 2 / 2)
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun _ ↦ by positivity
  have hρ_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ y)) volume :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous ρ)).aemeasurable
  have hρ_lt_top : ∀ᵐ y ∂volume, ENNReal.ofReal (ρ y) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hstd : stdGaussian E = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) :=
    stdGaussian_eq_withDensity_density
  have hρ_fderiv : ∀ y, HasFDerivAt ρ (toDual ℝ E (-ρ y • y)) y := fun y ↦ by
    have hnsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (toDual ℝ E ((2 : ℝ) • y)) y := by
      simpa only [sub_zero] using
        (hasGradientAt_iff_hasFDerivAt).1 (TauCeti.hasGradientAt_norm_sq_sub (0 : E) y)
    have h1 : HasDerivAt (fun r : ℝ ↦ c₀ * Real.exp (-r / 2))
        (c₀ * (Real.exp (-‖y‖ ^ 2 / 2) * (-1 / 2))) (‖y‖ ^ 2) := by
      have ha : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) (‖y‖ ^ 2) := by
        simpa using (hasDerivAt_id (‖y‖ ^ 2)).neg.div_const (2 : ℝ)
      simpa [mul_assoc] using (ha.exp).const_mul c₀
    change HasFDerivAt ((fun r : ℝ ↦ c₀ * Real.exp (-r / 2)) ∘ fun z : E ↦ ‖z‖ ^ 2) _ y
    convert h1.comp_hasFDerivAt y hnsq using 1
    ext v
    simp only [smul_apply, toDual_apply_apply, ρ, inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  have hprod_grad : ∀ y, HasGradientAt (fun z ↦ g z * ρ z) (ρ y • (∇ g y - g y • y)) y := fun y ↦ by
    have hgf : HasFDerivAt g (toDual ℝ E (∇ g y)) y := by
      rw [← hasGradientAt_iff_hasFDerivAt,
        ← (hg.differentiable one_ne_zero y).hasGradientAt.gradient]
      exact (hg.differentiable one_ne_zero y).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hgf.mul (hρ_fderiv y) using 1
    ext v
    simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul, inner_smul_left,
      inner_sub_left, conj_trivial]
    ring
  have hg_int : Integrable g (stdGaussian E) :=
    integrable_of_polyGrowth_stdGaussian hg.continuous.aestronglyMeasurable hg_bound
  have hdg_int : Integrable (fun y ↦ ∇ g y) (stdGaussian E) :=
    integrable_of_polyGrowth_stdGaussian (hg.continuous_gradient one_ne_zero).aestronglyMeasurable
      (fun y ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdg_bound y)
  have hgy_int : Integrable (fun y ↦ g y • y) (stdGaussian E) :=
    integrable_of_polyGrowth_stdGaussian (hg.continuous.smul continuous_id).aestronglyMeasurable
      (C := max C 0) (m := m + 1) fun y ↦ by
        rw [norm_smul, pow_succ]
        have h1 : ‖g y‖ ≤ max C 0 * (1 + ‖y‖) ^ m := (hg_bound y).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m))
        nlinarith [norm_nonneg y, mul_nonneg (le_max_right C 0)
          (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖) m)]
  have hgρ_int : Integrable (fun y ↦ g y * ρ y) volume := by
    rw [hstd] at hg_int
    refine ((integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_lt_top).1 hg_int).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hρ_nonneg y), smul_eq_mul, mul_comm]
  have hgrad_int : Integrable (∇ (fun z ↦ g z * ρ z)) volume := by
    have hdiff_int : Integrable (fun y ↦ ∇ g y - g y • y) (stdGaussian E) := hdg_int.sub hgy_int
    rw [hstd] at hdiff_int
    refine ((integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_lt_top).1 hdiff_int).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [(hprod_grad y).gradient, ENNReal.toReal_ofReal (hρ_nonneg y)]
  have hzero := integral_gradient_eq_zero_of_integrable
    (fun y ↦ (hprod_grad y).differentiableAt) hgρ_int hgrad_int
  have hzero' : ∫ y, (∇ g y - g y • y) ∂stdGaussian E = 0 := by
    rw [hstd, integral_withDensity_eq_integral_toReal_smul₀ hρ_meas hρ_lt_top]
    have hEq : (fun y ↦ (ENNReal.ofReal (ρ y)).toReal • (∇ g y - g y • y)) =
        ∇ (fun z ↦ g z * ρ z) := by
      ext y; rw [(hprod_grad y).gradient, ENNReal.toReal_ofReal (hρ_nonneg y)]
    rw [hEq, hzero]
  rw [integral_sub hdg_int hgy_int, sub_eq_zero] at hzero'
  exact hzero'.symm

private lemma integral_inner_gradient_stdGaussian (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hd2f : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    ∫ y, ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E =
      ouSigma t * ∫ y, Δ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  let b := stdOrthonormalBasis ℝ E
  let K : ℝ := max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m
  have hbound_aff : ∀ (F : Type _) [NormedAddCommGroup F] (h : E → F),
      (∀ z, ‖h z‖ ≤ C * (1 + ‖z‖) ^ m) →
      ∀ y, ‖h (Real.exp (-t) • x + ouSigma t • y)‖ ≤ K * (1 + ‖y‖) ^ m := by
    intro F _ h hh y
    calc ‖h (Real.exp (-t) • x + ouSigma t • y)‖
        ≤ C * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m := hh _
      _ ≤ max C 0 * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m)
      _ ≤ max C 0 * ((1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
          gcongr; exact one_add_norm_ouAffine_pow_le t x y m
      _ = K * (1 + ‖y‖) ^ m := by dsimp only [K]; ring
  have hcoord : ∀ i,
      ∫ y, ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E =
      ouSigma t * ∫ y, (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i)
        ∂stdGaussian E := fun i ↦ by
    let g : E → ℝ := fun y ↦ ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ
    have hg_eq : g = fun y ↦ fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y) (b i) := by
      ext y; change ⟪b i, ∇ f _⟫_ℝ = _
      rw [real_inner_comm, ← toDual_apply_apply, TauCeti.gradient_eq_toDual_symm_comp_fderiv,
        Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    have hg_cd : ContDiff ℝ 1 g := by
      rw [hg_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
        (hf'.comp (contDiff_const.add (contDiff_const.smul contDiff_id)))
    have hdg : ∀ y, HasFDerivAt g
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
          (ouSigma t • fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y))) y := fun y ↦ by
      rw [hg_eq]
      have haff : HasFDerivAt (fun w : E ↦ Real.exp (-t) • x + ouSigma t • w)
          (ouSigma t • ContinuousLinearMap.id ℝ E) y :=
        ((hasFDerivAt_id y).const_smul (ouSigma t)).const_add (Real.exp (-t) • x)
      have h2 := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp y
        ((hf'.differentiable one_ne_zero _).hasFDerivAt.comp y haff)
      have heq : (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
            ((fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y)).comp
              (ouSigma t • ContinuousLinearMap.id ℝ E)) =
          (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
            (ouSigma t • fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y)) := by
        ext v; simp
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, heq] using h2
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hg_bound : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖) ^ m := fun y ↦ by
      rw [hg_eq]
      calc ‖fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y) (b i)‖
          ≤ ‖fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y)‖ * ‖b i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y)‖ := by rw [hb1, mul_one]
        _ ≤ K * (1 + ‖y‖) ^ m := hbound_aff _ (fderiv ℝ f) hdf y
    have hdg_bound : ∀ y, ‖fderiv ℝ g y‖ ≤ K * (1 + ‖y‖) ^ m := fun y ↦ by
      rw [(hdg y).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.apply_apply,
        norm_smul, Real.norm_of_nonneg (ouSigma_nonneg t)]
      calc ouSigma t * ‖(fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) v) (b i)‖
          ≤ 1 * (‖fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y)‖ * ‖v‖ * ‖b i‖) := by
            gcongr
            · exact ouSigma_le_one t
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ = ‖fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y)‖ * ‖v‖ := by rw [hb1]; ring
        _ ≤ K * (1 + ‖y‖) ^ m * ‖v‖ := mul_le_mul_of_nonneg_right
            (hbound_aff _ (fderiv ℝ (fderiv ℝ f))
              (fun z ↦ (norm_fderiv_fderiv_le_norm_iteratedFDeriv_two f z).trans (hd2f z)) y)
            (norm_nonneg v)
    have hibp := integral_smul_id_eq_integral_gradient_stdGaussian hg_cd hg_bound hdg_bound
    have hgy_int : Integrable (fun y ↦ g y • y) (stdGaussian E) :=
      integrable_of_polyGrowth_stdGaussian
        (hg_cd.continuous.smul continuous_id).aestronglyMeasurable
        (C := K) (m := m + 1) fun y ↦ by
          rw [norm_smul, pow_succ]
          nlinarith [hg_bound y, norm_nonneg y, show (0 : ℝ) ≤ K * (1 + ‖y‖) ^ m by positivity]
    have hgrad_int : Integrable (fun y ↦ ∇ g y) (stdGaussian E) :=
      integrable_of_polyGrowth_stdGaussian
        (hg_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
        (fun y ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdg_bound y)
    have hL := congrArg (toDual ℝ E (b i)) hibp
    rw [← ContinuousLinearMap.integral_comp_comm (toDual ℝ E (b i)) hgy_int,
      ← ContinuousLinearMap.integral_comp_comm (toDual ℝ E (b i)) hgrad_int] at hL
    have hL_lhs : ∫ y, (toDual ℝ E (b i)) (g y • y) ∂stdGaussian E =
        ∫ y, ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [g, mul_comm])
    have hL_rhs : ∫ y, (toDual ℝ E (b i)) (∇ g y) ∂stdGaussian E =
        ouSigma t * ∫ y, (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i)
          ∂stdGaussian E := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [toDual_apply_apply, real_inner_comm, ← toDual_apply_apply,
        TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply, (hdg y).fderiv]
      simp [smul_eq_mul]
    rw [← hL_lhs, hL, hL_rhs]
  have hint_lhs : ∀ i, Integrable
      (fun y ↦ ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ)
      (stdGaussian E) := fun i ↦ by
    have hcont : Continuous (fun y ↦
        ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) :=
      (continuous_const.inner continuous_id).mul
        (continuous_const.inner ((hf1.continuous_gradient one_ne_zero).comp (by fun_prop)))
    refine integrable_of_polyGrowth_stdGaussian hcont.aestronglyMeasurable
      (C := K) (m := m + 1) fun y ↦ ?_
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ‖⟪b i, y⟫_ℝ‖ ≤ ‖y‖ := by simpa [hb1] using abs_real_inner_le_norm (b i) y
    have h2 : ‖⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ‖ ≤ K * (1 + ‖y‖) ^ m :=
      (abs_real_inner_le_norm _ _).trans <| by
        rw [hb1, one_mul, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hbound_aff _ (fderiv ℝ f) hdf y
    rw [norm_mul, pow_succ]
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    nlinarith [show (0 : ℝ) ≤ K * (1 + ‖y‖) ^ m by positivity, norm_nonneg y]
  have hint_rhs : ∀ i, Integrable
      (fun y ↦ (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i))
      (stdGaussian E) := fun i ↦ by
    let gᵢ : E → ℝ := fun z ↦ (fderiv ℝ (fderiv ℝ f) z (b i)) (b i)
    have hcont : Continuous (fun y ↦ gᵢ (Real.exp (-t) • x + ouSigma t • y)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp
          ((hf'.continuous_fderiv one_ne_zero).comp (by fun_prop)))
    refine integrable_comp_ouAffine_of_polyGrowth t x (g := gᵢ) hcont.aestronglyMeasurable
      (C := C) (m := m) fun z ↦ ?_
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    calc ‖gᵢ z‖ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b i‖ * ‖b i‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by rw [hb1]; ring
      _ ≤ ‖iteratedFDeriv ℝ 2 f z‖ := norm_fderiv_fderiv_le_norm_iteratedFDeriv_two f z
      _ ≤ C * (1 + ‖z‖) ^ m := hd2f z
  calc ∫ y, ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E
      = ∫ y, ∑ i, ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ
          ∂stdGaussian E := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simpa only [real_inner_comm (b _)] using
          (b.sum_inner_mul_inner y (∇ f (Real.exp (-t) • x + ouSigma t • y))).symm
    _ = ∑ i, ∫ y, ⟪b i, y⟫_ℝ * ⟪b i, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ
          ∂stdGaussian E := integral_finset_sum_real Finset.univ (fun i _ ↦ hint_lhs i)
    _ = ∑ i, ouSigma t *
          ∫ y, (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i)
            ∂stdGaussian E := Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = ouSigma t * ∑ i,
          ∫ y, (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i)
            ∂stdGaussian E := by rw [Finset.mul_sum]
    _ = ouSigma t * ∫ y,
          ∑ i, (fderiv ℝ (fderiv ℝ f) (Real.exp (-t) • x + ouSigma t • y) (b i)) (b i)
            ∂stdGaussian E := by rw [← integral_finset_sum_real Finset.univ (fun i _ ↦ hint_rhs i)]
    _ = ouSigma t * ∫ y, Δ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E := by
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]

private lemma hasDerivAt_stdGaussianMehler_raw {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} {m : ℕ}
    (hf_bound : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hdf_bound : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasDerivAt (fun s ↦ stdGaussianMehler s f x)
      (∫ y, (-Real.exp (-t) * ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ +
        (Real.exp (-2 * t) / ouSigma t) * ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ)
        ∂stdGaussian E) t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfun : (fun s ↦ stdGaussianMehler s f x) =
      fun s ↦ ∫ y, f (Real.exp (-s) • x + ouSigma s • y) ∂stdGaussian E :=
    funext fun s ↦ by rw [stdGaussianMehler_def, ouSigma_def]
  rw [hfun]
  have hs_nhds : Set.Ioo (t / 2) (t + 1) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hσ_half : 0 < ouSigma (t / 2) := ouSigma_pos (half_pos ht)
  let M : ℝ := max C 0 * (1 + ‖x‖) ^ m * (‖x‖ + (ouSigma (t / 2))⁻¹)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Set.Ioo (t / 2) (t + 1))
    (F := fun s y ↦ f (Real.exp (-s) • x + ouSigma s • y))
    (F' := fun s y ↦ -Real.exp (-s) * ⟪x, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ +
      (Real.exp (-2 * s) / ouSigma s) * ⟪y, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ)
    (bound := fun y : E ↦ M * (1 + ‖y‖) ^ (m + 1)) hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s ↦
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact integrable_comp_ouAffine_of_polyGrowth t x
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable hf_bound
  · have hg : Continuous (fun y ↦ ∇ f (Real.exp (-t) • x + ouSigma t • y)) :=
      (hf1.continuous_gradient one_ne_zero).comp (by fun_prop)
    exact ((continuous_const.mul (continuous_const.inner hg)).add
      (continuous_const.mul (continuous_id.inner hg))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [hs.1]
    have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hexp2 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hσ_pos : 0 < ouSigma s := ouSigma_pos hs_pos
    have hratio : Real.exp (-2 * s) / ouSigma s ≤ (ouSigma (t / 2))⁻¹ := by
      calc Real.exp (-2 * s) / ouSigma s ≤ 1 / ouSigma s :=
            div_le_div_of_nonneg_right hexp2 hσ_pos.le
        _ ≤ 1 / ouSigma (t / 2) := one_div_le_one_div_of_le hσ_half (ouSigma_mono hs.1.le)
        _ = (ouSigma (t / 2))⁻¹ := one_div _
    have hgrad_le : ‖∇ f (Real.exp (-s) • x + ouSigma s • y)‖ ≤
        max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      calc ‖fderiv ℝ f (Real.exp (-s) • x + ouSigma s • y)‖
          ≤ C * (1 + ‖Real.exp (-s) • x + ouSigma s • y‖) ^ m := hdf_bound _
        _ ≤ max C 0 * (1 + ‖Real.exp (-s) • x + ouSigma s • y‖) ^ m :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) m)
        _ ≤ max C 0 * ((1 + Real.exp (-s) * ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
            gcongr; exact one_add_norm_ouAffine_pow_le s x y m
        _ ≤ max C 0 * ((1 + 1 * ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by gcongr
        _ = max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by ring
    have h1 : ‖-Real.exp (-s) * ⟪x, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖ ≤
        ‖x‖ * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-s) * ‖⟪x, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖
          ≤ 1 * (‖x‖ * ‖∇ f (Real.exp (-s) • x + ouSigma s • y)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by rw [one_mul]; gcongr
    have h2 : ‖(Real.exp (-2 * s) / ouSigma s) *
          ⟪y, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖ ≤
        (ouSigma (t / 2))⁻¹ * ‖y‖ * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hσ_pos.le)]
      calc (Real.exp (-2 * s) / ouSigma s) * ‖⟪y, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖
          ≤ (ouSigma (t / 2))⁻¹ * (‖y‖ * ‖∇ f (Real.exp (-s) • x + ouSigma s • y)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ (ouSigma (t / 2))⁻¹ * (‖y‖ * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m)) := by gcongr
        _ = (ouSigma (t / 2))⁻¹ * ‖y‖ * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by ring
    calc ‖-Real.exp (-s) * ⟪x, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ +
            (Real.exp (-2 * s) / ouSigma s) * ⟪y, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖
        ≤ ‖-Real.exp (-s) * ⟪x, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖ +
          ‖(Real.exp (-2 * s) / ouSigma s) * ⟪y, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ‖ :=
          norm_add_le _ _
      _ ≤ (‖x‖ + (ouSigma (t / 2))⁻¹ * ‖y‖) * (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
          linarith
      _ ≤ (‖x‖ + (ouSigma (t / 2))⁻¹) * (1 + ‖y‖) *
            (max C 0 * (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) := by
          gcongr
          nlinarith [show (0 : ℝ) ≤ (ouSigma (t / 2))⁻¹ by positivity, norm_nonneg x, norm_nonneg y]
      _ = M * (1 + ‖y‖) ^ (m + 1) := by dsimp only [M]; rw [pow_succ]; ring
  · exact (integrable_one_add_norm_pow_stdGaussian (E := E) (m + 1)).const_mul M
  · refine Filter.Eventually.of_forall fun y s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • x) ((-Real.exp (-s)) • x) s := by
      simpa [mul_neg_one] using ((hasDerivAt_id s).neg.exp).smul_const x
    have hd2 : HasDerivAt (fun r : ℝ ↦ ouSigma r • y) ((Real.exp (-2 * s) / ouSigma s) • y) s :=
      (hasDerivAt_ouSigma hs_pos).smul_const y
    have hadd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • x + ouSigma r • y)
        ((-Real.exp (-s)) • x + (Real.exp (-2 * s) / ouSigma s) • y) s := hd1.add hd2
    have hcomp := (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s hadd
    have hgrad_apply : ∀ v : E, fderiv ℝ f (Real.exp (-s) • x + ouSigma s • y) v =
        ⟪v, ∇ f (Real.exp (-s) • x + ouSigma s • y)⟫_ℝ := fun v ↦ by
      rw [real_inner_comm, ← toDual_apply_apply, TauCeti.gradient_eq_toDual_symm_comp_fderiv,
        Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa only [Function.comp_def, hgrad_apply, inner_add_left, inner_smul_left,
      conj_trivial] using hcomp

private lemma integrable_inner_id_gradient_ouAffine (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    Integrable (fun y ↦ ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) (stdGaussian E) := by
  have hcont : Continuous (fun y ↦ ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) :=
    continuous_id.inner ((hf.continuous_gradient one_ne_zero).comp (by fun_prop))
  refine integrable_of_polyGrowth_stdGaussian hcont.aestronglyMeasurable
    (C := max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m) (m := m + 1) fun y ↦ ?_
  calc ‖⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ‖
      ≤ ‖y‖ * ‖fderiv ℝ f (Real.exp (-t) • x + ouSigma t • y)‖ := by
        rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (C * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m) :=
        mul_le_mul_of_nonneg_left (hdf _) (norm_nonneg _)
    _ ≤ ‖y‖ * (max C 0 * (1 + ‖Real.exp (-t) • x + ouSigma t • y‖) ^ m) := by
        gcongr; exact le_max_left C 0
    _ ≤ ‖y‖ * (max C 0 * ((1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m)) := by
        gcongr; exact one_add_norm_ouAffine_pow_le t x y m
    _ ≤ max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [show (0 : ℝ) ≤ max C 0 * (1 + Real.exp (-t) * ‖x‖) ^ m * (1 + ‖y‖) ^ m
          by positivity]

/-- **Backward Kolmogorov equation**: for `0 < t` and `f ∈ C²(E)` with polynomially bounded
`f`, `Df`, and `D²f`,
`(d/dt) (stdGaussianMehler t f x) = ouGenerator (stdGaussianMehler t f) x`. -/
theorem hasDerivAt_stdGaussianMehler_eq_ouGenerator {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} {m : ℕ}
    (hf_bound : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hdf_bound : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hd2f_bound : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasDerivAt (fun s ↦ stdGaussianMehler s f x)
      (ouGenerator (stdGaussianMehler t f) x) t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hraw := hasDerivAt_stdGaussianMehler_raw ht hf hf_bound hdf_bound x
  have hint_grad : Integrable (fun y ↦ ∇ f (Real.exp (-t) • x + ouSigma t • y))
      (stdGaussian E) :=
    integrable_comp_ouAffine_of_polyGrowth t x
      ((hf1.continuous_gradient one_ne_zero).comp (by fun_prop)).aestronglyMeasurable
      (fun z ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdf_bound z)
  have hint1 : Integrable (fun y ↦
      -Real.exp (-t) * ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) (stdGaussian E) :=
    ((toDual ℝ E x).integrable_comp hint_grad).const_mul (-Real.exp (-t))
  have hint2 : Integrable (fun y ↦
      (Real.exp (-2 * t) / ouSigma t) * ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ)
      (stdGaussian E) :=
    (integrable_inner_id_gradient_ouAffine t hf1 hdf_bound x).const_mul _
  have hval : ∫ y, (-Real.exp (-t) * ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ +
        (Real.exp (-2 * t) / ouSigma t) * ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ)
        ∂stdGaussian E =
      ouGenerator (stdGaussianMehler t f) x := by
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_inner_gradient_stdGaussian t hf hdf_bound hd2f_bound x,
      ouGenerator_apply, laplacian_stdGaussianMehler t hf hdf_bound hd2f_bound x,
      gradient_stdGaussianMehler_of_polyGrowth t hf1 hdf_bound x, inner_smul_right]
    have hcomm : ∫ y, ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E =
        ⟪x, ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E⟫_ℝ :=
      ContinuousLinearMap.integral_comp_comm (toDual ℝ E x) hint_grad
    rw [hcomm]
    have hσne : ouSigma t ≠ 0 := (ouSigma_pos ht).ne'
    field_simp [hσne]; ring
  rwa [hval] at hraw

/-- **Forward Kolmogorov equation**: for `0 < t` and `f ∈ C²(E)` with polynomially bounded
`f`, `Df`, and `D²f`,
`(d/dt) (stdGaussianMehler t f x) = stdGaussianMehler t (ouGenerator f) x`. -/
theorem hasDerivAt_stdGaussianMehler {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} {m : ℕ}
    (hf_bound : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hdf_bound : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hd2f_bound : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) (x : E) :
    HasDerivAt (fun s ↦ stdGaussianMehler s f x)
      (stdGaussianMehler t (ouGenerator f) x) t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hback := hasDerivAt_stdGaussianMehler_eq_ouGenerator ht hf hf_bound hdf_bound hd2f_bound x
  have hcomm_gen : ouGenerator (stdGaussianMehler t f) x =
      stdGaussianMehler t (ouGenerator f) x := by
    have hsq : ouSigma t ^ 2 + Real.exp (-2 * t) = 1 := by
      have h1 : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      rw [ouSigma_def, Real.sq_sqrt h1]; ring
    have hint_lap : Integrable (fun y ↦ Δ f (Real.exp (-t) • x + ouSigma t • y))
        (stdGaussian E) :=
      integrable_comp_ouAffine_of_polyGrowth t x
        (hf.continuous_laplacian.comp (by fun_prop)).aestronglyMeasurable
        (C := (Module.finrank ℝ E : ℝ) * max C 0) (m := m) fun z ↦
          calc ‖Δ f z‖ ≤ (Module.finrank ℝ E : ℝ) * ‖fderiv ℝ (fderiv ℝ f) z‖ :=
                TauCeti.norm_laplacian_le f z
            _ ≤ (Module.finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 f z‖ :=
                mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_le_norm_iteratedFDeriv_two f z)
                  (Nat.cast_nonneg _)
            _ ≤ (Module.finrank ℝ E : ℝ) * (C * (1 + ‖z‖) ^ m) :=
                mul_le_mul_of_nonneg_left (hd2f_bound z) (Nat.cast_nonneg _)
            _ ≤ (Module.finrank ℝ E : ℝ) * (max C 0 * (1 + ‖z‖) ^ m) := by
                gcongr; exact le_max_left C 0
            _ = (Module.finrank ℝ E : ℝ) * max C 0 * (1 + ‖z‖) ^ m := by ring
    have hint_grad : Integrable (fun y ↦ ∇ f (Real.exp (-t) • x + ouSigma t • y))
        (stdGaussian E) :=
      integrable_comp_ouAffine_of_polyGrowth t x
        ((hf1.continuous_gradient one_ne_zero).comp (by fun_prop)).aestronglyMeasurable
        (fun z ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdf_bound z)
    have hint_y := integrable_inner_id_gradient_ouAffine t hf1 hdf_bound x
    have hint_x : Integrable (fun y ↦
        Real.exp (-t) * ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) (stdGaussian E) :=
      ((toDual ℝ E x).integrable_comp hint_grad).const_mul (Real.exp (-t))
    have hEqX : (fun y ↦
        ⟪Real.exp (-t) • x + ouSigma t • y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ) =
        fun y ↦ Real.exp (-t) * ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ +
          ouSigma t * ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ := by
      ext y; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
    have hint_X : Integrable (fun y ↦
        ⟪Real.exp (-t) • x + ouSigma t • y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ)
        (stdGaussian E) := by rw [hEqX]; exact hint_x.add (hint_y.const_mul (ouSigma t))
    have hcomm : ∫ y, ⟪x, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E =
        ⟪x, ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E⟫_ℝ :=
      ContinuousLinearMap.integral_comp_comm (toDual ℝ E x) hint_grad
    have hsplit : ∫ y, ⟪Real.exp (-t) • x + ouSigma t • y,
          ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E =
        Real.exp (-t) * ⟪x, ∫ y, ∇ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E⟫_ℝ +
          ouSigma t * ∫ y, ⟪y, ∇ f (Real.exp (-t) • x + ouSigma t • y)⟫_ℝ ∂stdGaussian E := by
      rw [hEqX, integral_add hint_x (hint_y.const_mul (ouSigma t)), integral_const_mul,
        integral_const_mul, hcomm]
    rw [ouGenerator_apply, laplacian_stdGaussianMehler t hf hdf_bound hd2f_bound x,
      gradient_stdGaussianMehler_of_polyGrowth t hf1 hdf_bound x, inner_smul_right,
      stdGaussianMehler_def]
    simp_rw [ouGenerator_apply, ← ouSigma_def]
    rw [integral_sub hint_lap hint_X, hsplit,
      integral_inner_gradient_stdGaussian t hf hdf_bound hd2f_bound x]
    linear_combination (∫ y, Δ f (Real.exp (-t) • x + ouSigma t • y) ∂stdGaussian E) * hsq
  rwa [hcomm_gen] at hback

end DerivativeAndKolmogorov

/-! ### Non-vacuity and boundary sharpness witnesses -/

section Witnesses

private lemma stdGaussian_real_eq_gaussianReal_zero_one :
    stdGaussian ℝ = gaussianReal 0 1 := by
  rw [stdGaussian_eq_withDensity_density, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [gaussianPDF_def, gaussianPDFReal_def, Module.finrank_self, Nat.cast_one, sub_zero,
    NNReal.coe_one, mul_one, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π), neg_div]

/-- Linear Hermite eigenfunction witness on `ℝ`: `stdGaussianMehler t id x = exp (-t) * x`. -/
example (t x : ℝ) : stdGaussianMehler t id x = Real.exp (-t) * x := by
  rw [stdGaussianMehler_real_eq_mehler, TauCeti.Probability.mehler_id]

/-- Quadratic Hermite eigenfunction witness on `ℝ`: for `0 ≤ t`,
`stdGaussianMehler t (fun z ↦ z ^ 2 - 1) x = exp (-2 * t) * (x ^ 2 - 1)`. -/
example {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    stdGaussianMehler t (fun z : ℝ ↦ z ^ 2 - 1) x = Real.exp (-2 * t) * (x ^ 2 - 1) := by
  have h1 : Integrable (fun y : ℝ ↦ y) (stdGaussian ℝ) :=
    integrable_of_polyGrowth_stdGaussian (by fun_prop) (C := 1) (m := 1) fun y ↦ by
      rw [one_mul, pow_one]; linarith
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) (stdGaussian ℝ) :=
    integrable_of_polyGrowth_stdGaussian (by fun_prop) (C := 1) (m := 2) fun y ↦ by
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg y)]
      have : ‖y‖ = |y| := Real.norm_eq_abs y
      nlinarith [abs_nonneg y, sq_abs y]
  have hint_id : ∫ y : ℝ, y ∂stdGaussian ℝ = 0 := by
    rw [stdGaussian_real_eq_gaussianReal_zero_one, integral_id_gaussianReal]
  have hint_sq : ∫ y : ℝ, y ^ 2 ∂stdGaussian ℝ = 1 := by
    rw [stdGaussian_real_eq_gaussianReal_zero_one, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  have hsq : ouSigma t ^ 2 + Real.exp (-2 * t) = 1 := by
    have hnn : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    rw [ouSigma_def, Real.sq_sqrt hnn]; ring
  rw [stdGaussianMehler_def]
  simp_rw [← ouSigma_def, smul_eq_mul]
  have hexp : (fun y : ℝ ↦ (Real.exp (-t) * x + ouSigma t * y) ^ 2 - 1) =
      fun y ↦ ((Real.exp (-t) * x) ^ 2 - 1) +
        ((2 * Real.exp (-t) * x * ouSigma t) * y + ouSigma t ^ 2 * y ^ 2) := by ext y; ring
  have h12 : Integrable
      (fun y : ℝ ↦ (2 * Real.exp (-t) * x * ouSigma t) * y + ouSigma t ^ 2 * y ^ 2)
      (stdGaussian ℝ) := (h1.const_mul _).add (h2.const_mul _)
  rw [hexp, integral_add (integrable_const _) h12,
    integral_add (h1.const_mul _) (h2.const_mul _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, integral_const_mul, hint_id, hint_sq]
  have h2t : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linear_combination x ^ 2 * h2t + hsq

/-- Sharpness of `0 ≤ t` in Gaussian invariance: at `t = -1 < 0`,
`∫ x, stdGaussianMehler (-1) (fun z : ℝ ↦ z ^ 2) x ∂stdGaussian ℝ ≠ ∫ x, x ^ 2 ∂stdGaussian ℝ`. -/
example :
    ∫ x, stdGaussianMehler (-1) (fun z : ℝ ↦ z ^ 2) x ∂stdGaussian ℝ ≠
      ∫ x, x ^ 2 ∂stdGaussian ℝ := by
  have hσ : Real.sqrt (1 - Real.exp (-2 * (-1 : ℝ))) = 0 := by
    refine Real.sqrt_eq_zero_of_nonpos ?_
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hmul : (-2 : ℝ) * (-1 : ℝ) = 2 := by norm_num
    rw [hmul]; linarith
  have hpt : ∀ x : ℝ, stdGaussianMehler (-1) (fun z : ℝ ↦ z ^ 2) x =
      Real.exp 2 * x ^ 2 := fun x ↦ by
    rw [stdGaussianMehler_def, hσ]
    simp only [neg_neg, smul_eq_mul, zero_mul, add_zero, integral_const, probReal_univ]
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  simp_rw [hpt, integral_const_mul]
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂stdGaussian ℝ = 1 := by
    rw [stdGaussian_real_eq_gaussianReal_zero_one, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  rw [hint_sq, mul_one]
  exact (Real.one_lt_exp_iff.2 (by norm_num)).ne'

end Witnesses

end PaperLib.ProbabilityTheory
