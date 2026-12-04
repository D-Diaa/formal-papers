/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.MehlerSemigroup
public import PaperLib.Probability.Malliavin.HermiteIBP

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Mehler Integration-by-Parts Higher-Derivative $L^2$ Regularity

This module proves $C^\infty$ smoothing, exact multivariate Mehler integration-by-parts formulas,
and dimension-free higher-derivative $L^2(\gamma)$ regularity bounds for the multivariate
Ornstein--Uhlenbeck (Mehler) semigroup `ProbabilityTheory.stdGaussianMehler` on a
finite-dimensional real inner product space `E` equipped with its standard Gaussian probability
measure `stdGaussian E`:
$$P_t g(x) = \int_E g\bigl(e^{-t} x + \sigma(t)\,z\bigr)\,\mathrm{d}\gamma(z),
\qquad \sigma(t) = \sqrt{1 - e^{-2t}}.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.contDiff_stdGaussianMehler`: for $t > 0$ and $g \in L^2(\gamma)$,
  $P_t g \in C^\infty(E)$.
- `PaperLib.ProbabilityTheory.iteratedFDeriv_stdGaussianMehler_eq_hermiteProd`: exact multivariate
  Mehler integration-by-parts formula expressing
  $D^m(P_t g)(x)(b_{r(0)}, \dots, b_{r(m-1)})$ in terms of multivariate probabilists' Hermite
  products `ProbabilityTheory.hermiteProd`.
- `PaperLib.ProbabilityTheory.iteratedFDeriv_stdGaussianMehler_succ_eq_fderiv_hermiteProd`:
  order $k + 1$ variant for $f \in C^1(E)$ with $f \in L^2(\gamma)$ and $\|Df\| \in L^2(\gamma)$,
  shifting one derivative onto $Df$ and the remaining $k$ derivatives onto `hermiteProd`.
- `PaperLib.ProbabilityTheory.sum_iteratedFDeriv_stdGaussianMehler_sq_le` and
  `PaperLib.ProbabilityTheory.norm_iteratedFDeriv_stdGaussianMehler_sq_le`: pointwise
  Hilbert--Schmidt and operator-norm squared bounds on $D^{k+1}(P_t f)(x)$.
- `PaperLib.ProbabilityTheory.integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le` and
  `PaperLib.ProbabilityTheory.eLpNorm_norm_iteratedFDeriv_stdGaussianMehler_le`: dimension-free
  $L^2(\gamma)$ higher-derivative regularity estimates for $D^{k+1}(P_t f)$.
- `PaperLib.ProbabilityTheory.integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le_zero_deriv`:
  zero-derivative $L^2(\gamma)$ smoothing bound for $D^k(P_t g)$ when $g \in L^2(\gamma)$.

## References

- D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de Probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, 1985, pp. 177–206, DOI:10.1007/BFb0075847.
- V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs 62,
  American Mathematical Society, 1998, DOI:10.1090/surv/062.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2005, DOI:10.1090/surv/089.
- M. Ledoux, I. Nourdin, and G. Peccati, *Stein's method, logarithmic Sobolev and transport
  inequalities*, Geometric and Functional Analysis 25 (2015), 256–306,
  DOI:10.1007/s00039-015-0312-0.
- T. Bonis, *Stein's method for normal approximation in Wasserstein distances with application to
  the multivariate central limit theorem*, Probability Theory and Related Fields 178 (2020),
  827–860, DOI:10.1007/s00440-020-00989-4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace Polynomial
open scoped ContDiff ENNReal NNReal Gradient RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Private Gaussian density, Hermite kernel, and combinatorics helpers -/

section Helpers

private lemma integrable_finset_sum_aux {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasFDerivAt_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {φ : ι → E → ℝ} {φ' : ι → E →L[ℝ] ℝ} {x : E}
    (hφ : ∀ i ∈ s, HasFDerivAt (φ i) (φ' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, φ i y)
      (∑ i ∈ s, (∏ l ∈ s.erase i, φ l x) • φ' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert j s hj ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert j s, φ i y) = fun y ↦ φ j y * ∏ i ∈ s, φ i y := by
      ext y; exact Finset.prod_insert hj
    rw [hfun]
    refine ((hφ j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))).congr_fderiv ?_
    rw [Finset.sum_insert hj, Finset.erase_insert hj, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    rw [Finset.erase_insert_of_ne hij, Finset.prod_insert (by simp [hj]), smul_smul]

private lemma ouSigma_sq_eq {t : ℝ} (ht : 0 ≤ t) : ouSigma t ^ 2 = 1 - Real.exp (-2 * t) := by
  rw [ouSigma_def, Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))]

private lemma exp_neg_sq (t : ℝ) : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

section KernelBasics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative Radon--Nikodym density of `N(exp (-t) • x, ouSigma t ^ 2 • I)` with respect to
`stdGaussian E`. -/
private def ouRelDensity (t : ℝ) (x u : E) : ℝ :=
  (ouSigma t ^ Module.finrank ℝ E)⁻¹ *
    Real.exp (-‖u - Real.exp (-t) • x‖ ^ 2 / (2 * ouSigma t ^ 2) + ‖u‖ ^ 2 / 2)

private lemma ouRelDensity_pos {t : ℝ} (ht : 0 < t) (x u : E) : 0 < ouRelDensity t x u := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht; unfold ouRelDensity; positivity

private lemma continuous_ouRelDensity (t : ℝ) (x : E) : Continuous (ouRelDensity t x) := by
  unfold ouRelDensity; fun_prop

private lemma ouKernelPDF_eq_stdGaussianPDF_mul_ouRelDensity {t : ℝ} (ht : 0 < t) (x u : E) :
    (2 * π * ouSigma t ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖u - Real.exp (-t) • x‖ ^ 2 / (2 * ouSigma t ^ 2)) =
      ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)) *
        ouRelDensity t x u := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  set d : ℕ := Module.finrank ℝ E
  have hpow : (2 * π * ouSigma t ^ 2) ^ (-(d : ℝ) / 2) =
      (2 * π) ^ (-(d : ℝ) / 2) * (ouSigma t ^ d)⁻¹ := by
    have h2 : -(d : ℝ) = (2 : ℕ) * (-(d : ℝ) / 2) := by ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (ouSigma t) 2,
      ← Real.rpow_mul hσ.le, ← h2, Real.rpow_neg hσ.le, Real.rpow_natCast]
  have hexp : Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (‖u‖ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -‖u‖ ^ 2 / 2 + ‖u‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
  unfold ouRelDensity
  rw [hpow, Real.exp_add]
  linear_combination ((2 * π) ^ (-(d : ℝ) / 2) * (ouSigma t ^ d)⁻¹ *
    Real.exp (-‖u - Real.exp (-t) • x‖ ^ 2 / (2 * ouSigma t ^ 2))) * (-hexp)

private lemma ouRelDensity_le {t : ℝ} (ht : 0 < t) (x u : E) :
    ouRelDensity t x u ≤ (ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (‖x‖ ^ 2 / 2) := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  unfold ouRelDensity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hnorm1 : ‖u - Real.exp (-t) • x‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * Real.exp (-t) * ⟪u, x⟫_ℝ + Real.exp (-2 * t) * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, exp_neg_sq]; ring
  have hnorm2_eq : Real.exp (-2 * t) * ‖u - Real.exp t • x‖ ^ 2 =
      Real.exp (-2 * t) * ‖u‖ ^ 2 - 2 * Real.exp (-t) * ⟪u, x⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow]
    have h1 : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * t) * Real.exp t ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    linear_combination (2 * ⟪u, x⟫_ℝ) * (-h1) + ‖x‖ ^ 2 * h2
  have hnum : -‖u - Real.exp (-t) • x‖ ^ 2 + ouSigma t ^ 2 * ‖u‖ ^ 2 - ouSigma t ^ 2 * ‖x‖ ^ 2 =
      -(Real.exp (-2 * t) * ‖u - Real.exp t • x‖ ^ 2) := by
    linear_combination -hnorm1 + (‖u‖ ^ 2 - ‖x‖ ^ 2) * ouSigma_sq_eq ht.le + hnorm2_eq
  have hrewrite :
      -‖u - Real.exp (-t) • x‖ ^ 2 / (2 * ouSigma t ^ 2) + ‖u‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 =
        -(Real.exp (-2 * t) * ‖u - Real.exp t • x‖ ^ 2) / (2 * ouSigma t ^ 2) := by
    rw [← hnum]; field_simp [hσ.ne']
  have hnonpos : -(Real.exp (-2 * t) * ‖u - Real.exp t • x‖ ^ 2) / (2 * ouSigma t ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity)
  linarith

private lemma hasDerivAt_hermite_mul_exp_neg_half_sq (n : ℕ) (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ aeval s (Polynomial.hermite n) * Real.exp (-s ^ 2 / 2))
      (-aeval w (Polynomial.hermite (n + 1)) * Real.exp (-w ^ 2 / 2)) w := by
  have h1 : HasDerivAt (fun s : ℝ ↦ aeval s (Polynomial.hermite n))
      (aeval w (Polynomial.derivative (Polynomial.hermite n))) w := by
    simpa only [show (fun s : ℝ ↦ Polynomial.eval s ((Polynomial.hermite n).map (algebraMap ℤ ℝ))) =
        fun s : ℝ ↦ aeval s (Polynomial.hermite n) from
          funext fun s ↦ by rw [Polynomial.eval_map, ← Polynomial.aeval_def],
      Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def] using
      ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).hasDerivAt w
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) ((-w) * Real.exp (-w ^ 2 / 2)) w := by
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-w) w := by
      convert (((hasDerivAt_pow 2 w).neg).div_const 2) using 1; ring
    simpa [mul_comm] using hsq.exp
  convert h1.mul h2 using 1
  have hsucc := congrArg (aeval w) (Polynomial.hermite_succ n)
  simp only [map_sub, map_mul, aeval_X] at hsucc; rw [hsucc]; ring

private lemma exists_poly_bound_hermite (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |aeval w (Polynomial.hermite n)| ≤ C * (1 + |w|) ^ n := by
  refine ⟨∑ k ∈ (Polynomial.hermite n).support, |((Polynomial.hermite n).coeff k : ℝ)|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun w ↦ ?_⟩
  rw [show aeval w (Polynomial.hermite n) =
      ∑ k ∈ (Polynomial.hermite n).support, ((Polynomial.hermite n).coeff k : ℝ) * w ^ k by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; simp [Polynomial.sum_def], Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [abs_mul, abs_pow]
  have hk_le : k ≤ n := (Polynomial.le_natDegree_of_mem_supp k hk).trans
    (by rw [Polynomial.natDegree_hermite])
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg w) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg w]) hk_le)) (abs_nonneg _)

/-- Weighted Hermite-Gaussian kernel `K_α(x, u) = H_α((b^* (u - exp(-t) x)) / σ) * ρ_t(x, u)`. -/
private def ouHermiteKernel {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E)
    (t : ℝ) (α : I → ℕ) (x u : E) : ℝ :=
  hermiteProd α (fun j ↦ ⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t) * ouRelDensity t x u

private lemma ouHermiteKernel_eq_prod {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E)
    {t : ℝ} (ht : 0 < t) (α : I → ℕ) (x u : E) :
    ouHermiteKernel b t α x u =
      ((ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (‖u‖ ^ 2 / 2)) *
        ∏ j : I, (aeval (⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t)
          (Polynomial.hermite (α j)) *
          Real.exp (-(⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t) ^ 2 / 2)) := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  unfold ouHermiteKernel ouRelDensity
  rw [hermiteProd_apply, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum : ∑ j : I, -(⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t) ^ 2 / 2 =
      -‖u - Real.exp (-t) • x‖ ^ 2 / (2 * ouSigma t ^ 2) := by
    rw [← b.sum_sq_inner_right (u - Real.exp (-t) • x)]
    have hterm : ∀ j : I, -(⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t) ^ 2 / 2 =
        -(1 / (2 * ouSigma t ^ 2)) * ⟪b j, u - Real.exp (-t) • x⟫_ℝ ^ 2 := fun j ↦ by
      field_simp [hσ.ne']
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hsum, Real.exp_add]; ring

private lemma hasFDerivAt_ouHermiteKernel {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) (α : I → ℕ) (x u : E) :
    HasFDerivAt (fun y ↦ ouHermiteKernel b t α y u)
      (∑ j : I, (Real.exp (-t) / ouSigma t *
          ouHermiteKernel b t (Function.update α j (α j + 1)) x u) •
        (innerSL ℝ (b j))) x := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  let c₀ : ℝ := (ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (‖u‖ ^ 2 / 2)
  let w : I → E → ℝ := fun j y ↦ ⟪b j, u - Real.exp (-t) • y⟫_ℝ / ouSigma t
  let φ : I → E → ℝ := fun j y ↦
    aeval (w j y) (Polynomial.hermite (α j)) * Real.exp (-(w j y) ^ 2 / 2)
  rw [show (fun y ↦ ouHermiteKernel b t α y u) = fun y ↦ c₀ * ∏ j : I, φ j y from
    funext fun y ↦ ouHermiteKernel_eq_prod b ht α y u]
  have hw_deriv : ∀ j : I,
      HasFDerivAt (w j) (-(Real.exp (-t) / ouSigma t) • innerSL ℝ (b j)) x := fun j ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ u - Real.exp (-t) • y)
        ((-Real.exp (-t)) • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_const u x).sub
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (-t)))).congr_fderiv (by ext v; simp)
    rw [show w j = fun y ↦ (ouSigma t)⁻¹ * ⟪b j, u - Real.exp (-t) • y⟫_ℝ from
      funext fun y ↦ by simp [w, div_eq_inv_mul]]
    exact (((innerSL ℝ (b j)).hasFDerivAt.comp x h1).const_mul (ouSigma t)⁻¹).congr_fderiv
      (by ext v; simp [div_eq_mul_inv]; ring)
  have hφ_deriv : ∀ j : I, HasFDerivAt (φ j)
      ((Real.exp (-t) / ouSigma t *
        (aeval (w j x) (Polynomial.hermite (α j + 1)) * Real.exp (-(w j x) ^ 2 / 2))) •
        innerSL ℝ (b j)) x := fun j ↦
    ((hasDerivAt_hermite_mul_exp_neg_half_sq (α j) (w j x)).comp_hasFDerivAt x
      (hw_deriv j)).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
  refine ((hasFDerivAt_finset_prod_real Finset.univ fun j _ ↦ hφ_deriv j).const_mul c₀).congr_fderiv
    ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ouHermiteKernel_eq_prod b ht (Function.update α j (α j + 1)) x u]
  have hprod_upd : ∏ l : I, (aeval (w l x) (Polynomial.hermite (Function.update α j (α j + 1) l)) *
      Real.exp (-(w l x) ^ 2 / 2)) =
      (aeval (w j x) (Polynomial.hermite (α j + 1)) * Real.exp (-(w j x) ^ 2 / 2)) *
        ∏ l ∈ Finset.univ.erase j, φ l x := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun l hl ↦ by
      simp [φ, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hprod_upd]; dsimp only [c₀]; ring

private lemma exists_ouHermiteKernel_ball_bound {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) (α : I → ℕ) (x₀ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ 1, ∀ u : E,
      |ouHermiteKernel b t α x u| ≤ C * (1 + ‖u‖) ^ (∑ j : I, α j) := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  choose Cj hCj_nn hCj using fun j : I ↦ exists_poly_bound_hermite (α j)
  set R : ℝ := ‖x₀‖ + 1
  set K : ℝ := max (1 / ouSigma t) (1 + Real.exp (-t) * R / ouSigma t)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hprod_Cj_nn : 0 ≤ ∏ j : I, Cj j := Finset.prod_nonneg fun j _ ↦ hCj_nn j
  set C₀ : ℝ := (∏ j : I, Cj j) * K ^ (∑ j : I, α j) *
      ((ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (R ^ 2 / 2))
  refine ⟨C₀, by dsimp only [C₀]; positivity, fun x hx u ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    linarith [norm_sub_norm_le x x₀]
  unfold ouHermiteKernel
  rw [abs_mul, abs_of_pos (ouRelDensity_pos ht x u), hermiteProd_apply, Finset.abs_prod]
  have hH : ∏ j : I, |aeval (⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t)
      (Polynomial.hermite (α j))| ≤
      (∏ j : I, Cj j) * K ^ (∑ j : I, α j) * (1 + ‖u‖) ^ (∑ j : I, α j) := by
    calc ∏ j : I, |aeval (⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t)
            (Polynomial.hermite (α j))|
        ≤ ∏ j : I, (Cj j * (1 + |⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t|) ^ (α j)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ hCj j _
      _ ≤ ∏ j : I, (Cj j * (K * (1 + ‖u‖)) ^ (α j)) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ mul_nonneg (hCj_nn j) (by positivity)) fun j _ ↦
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (hCj_nn j)
          have hinner : |⟪b j, u - Real.exp (-t) • x⟫_ℝ| ≤ ‖u‖ + Real.exp (-t) * R :=
            (abs_real_inner_le_norm _ _).trans <| by
              rw [b.orthonormal.1 j, one_mul]
              exact (norm_sub_le _ _).trans <| by
                rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
          rw [abs_div, abs_of_pos hσ]
          have hdiv : |⟪b j, u - Real.exp (-t) • x⟫_ℝ| / ouSigma t ≤
              (1 / ouSigma t) * ‖u‖ + Real.exp (-t) * R / ouSigma t := by
            rw [one_div_mul_eq_div, ← add_div]; exact div_le_div_of_nonneg_right hinner hσ.le
          have h2 : (1 + Real.exp (-t) * R / ouSigma t) + (1 / ouSigma t) * ‖u‖ ≤
              K + K * ‖u‖ := by gcongr; exacts [le_max_right _ _, le_max_left _ _]
          linarith
      _ = (∏ j : I, Cj j) * K ^ (∑ j : I, α j) * (1 + ‖u‖) ^ (∑ j : I, α j) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  have hρ : ouRelDensity t x u ≤ (ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (R ^ 2 / 2) :=
    (ouRelDensity_le ht x u).trans (by gcongr)
  calc (∏ j : I, |aeval (⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t)
          (Polynomial.hermite (α j))|) * ouRelDensity t x u
      ≤ ((∏ j : I, Cj j) * K ^ (∑ j : I, α j) * (1 + ‖u‖) ^ (∑ j : I, α j)) *
          ((ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (R ^ 2 / 2)) :=
        mul_le_mul hH hρ (ouRelDensity_pos ht x u).le
          (mul_nonneg (mul_nonneg hprod_Cj_nn (pow_nonneg hK_nn _)) (by positivity))
    _ = C₀ * (1 + ‖u‖) ^ (∑ j : I, α j) := by dsimp only [C₀]; ring

end KernelBasics

section MeasureAndCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_ofReal_ouRelDensity (t : ℝ) (x : E) :
    Measurable (fun u ↦ ENNReal.ofReal (ouRelDensity t x u)) :=
  ENNReal.continuous_ofReal.measurable.comp (continuous_ouRelDensity t x).measurable

private lemma integrable_stdGaussian_iff_volume {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G} :
    Integrable F (stdGaussian E) ↔
      Integrable (fun u ↦ ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖u‖ ^ 2 / 2)) • F u) volume := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]

private lemma integral_stdGaussian_eq_volume {F : E → ℝ} :
    ∫ u, F u ∂stdGaussian E =
      ∫ u, ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)) * F u ∂volume := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma map_ouAffine_stdGaussian_eq_withDensity {t : ℝ} (ht : 0 < t) (x : E) :
    (stdGaussian E).map (fun z ↦ Real.exp (-t) • x + ouSigma t • z) =
      (stdGaussian E).withDensity (fun u ↦ ENNReal.ofReal (ouRelDensity t x u)) := by
  rw [map_add_smul_stdGaussian (ouSigma_pos ht) (Real.exp (-t) • x),
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    ← withDensity_mul _ (by fun_prop) (measurable_ofReal_ouRelDensity t x)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ouKernelPDF_eq_stdGaussianPDF_mul_ouRelDensity ht x u]

private lemma integral_comp_ouAffine_eq_integral_ouRelDensity {t : ℝ} (ht : 0 < t) (x : E)
    {h : E → ℝ} (hh : AEStronglyMeasurable h (stdGaussian E)) :
    ∫ z, h (Real.exp (-t) • x + ouSigma t • z) ∂stdGaussian E =
      ∫ u, h u * ouRelDensity t x u ∂stdGaussian E := by
  have hmap := map_ouAffine_stdGaussian_eq_withDensity ht x
  have hmeas_aff : AEMeasurable (fun z : E ↦ Real.exp (-t) • x + ouSigma t • z) (stdGaussian E) :=
    (by fun_prop : Continuous (fun z : E ↦ Real.exp (-t) • x + ouSigma t • z)).aemeasurable
  have hh_map : AEStronglyMeasurable h
      ((stdGaussian E).map (fun z ↦ Real.exp (-t) • x + ouSigma t • z)) := by
    rw [hmap]; exact hh.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map hmeas_aff hh_map, hmap,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_ouRelDensity t x)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (ouRelDensity_pos ht x u).le, smul_eq_mul, mul_comm]

private lemma integrable_one_add_norm_pow_stdGaussian (m : ℕ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ m) (stdGaussian E) := by
  obtain ⟨c, hc, hexp⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  have hbound : ∀ y : E, ‖(1 + ‖y‖) ^ m‖ ≤
      ((m.factorial : ℝ) * Real.exp c / (c / 2) ^ m) * Real.exp (c * ‖y‖ ^ 2) := by
    intro y
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
    have hlin : (c / 2) * (1 + ‖y‖) ≤ c * (1 + ‖y‖ ^ 2) := by
      have : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
      nlinarith
    have hpow : ((c / 2) * (1 + ‖y‖)) ^ m ≤ (m.factorial : ℝ) * Real.exp (c * (1 + ‖y‖ ^ 2)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hlin m
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).1
        (Real.pow_div_factorial_le_exp (c * (1 + ‖y‖ ^ 2)) (by positivity) m)
      linarith
    rw [mul_pow, mul_add, mul_one, Real.exp_add] at hpow
    rw [← le_div_iff₀' (pow_pos (half_pos hc) m)] at hpow
    convert hpow using 1; ring
  exact (hexp.const_mul _).mono' (by fun_prop) (Filter.Eventually.of_forall hbound)

private lemma memLp_one_add_norm_pow_stdGaussian (m : ℕ) :
    MemLp (fun y : E ↦ (1 + ‖y‖) ^ m) 2 (stdGaussian E) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have heq : (fun y : E ↦ ((1 + ‖y‖) ^ m) ^ 2) = fun y ↦ (1 + ‖y‖) ^ (2 * m) := by
    ext y; rw [← pow_mul, mul_comm]
  rw [heq]; exact integrable_one_add_norm_pow_stdGaussian (2 * m)

private lemma memLp_comp_ouAffine_of_memLp {t : ℝ} (ht : 0 < t) (x : E) {h : E → ℝ}
    (hh : MemLp h 2 (stdGaussian E)) :
    MemLp (fun z ↦ h (Real.exp (-t) • x + ouSigma t • z)) 2 (stdGaussian E) := by
  have hmeas_aff : AEMeasurable (fun z : E ↦ Real.exp (-t) • x + ouSigma t • z) (stdGaussian E) :=
    (by fun_prop : Continuous (fun z : E ↦ Real.exp (-t) • x + ouSigma t • z)).aemeasurable
  have hmap := map_ouAffine_stdGaussian_eq_withDensity ht x
  have hh_map : AEStronglyMeasurable h
      ((stdGaussian E).map (fun z ↦ Real.exp (-t) • x + ouSigma t • z)) := by
    rw [hmap]; exact hh.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  refine (memLp_two_iff_integrable_sq (hh_map.comp_aemeasurable hmeas_aff)).2 ?_
  change Integrable ((h ^ 2) ∘ fun z ↦ Real.exp (-t) • x + ouSigma t • z) (stdGaussian E)
  rw [← integrable_map_measure (hh_map.pow 2) hmeas_aff, hmap,
    integrable_withDensity_iff_integrable_smul' (measurable_ofReal_ouRelDensity t x)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsq_int : Integrable (fun u ↦ h u ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  refine (hsq_int.const_mul
    ((ouSigma t ^ Module.finrank ℝ E)⁻¹ * Real.exp (‖x‖ ^ 2 / 2))).mono' ?_ ?_
  · have hcont : Continuous (fun u ↦ (ENNReal.ofReal (ouRelDensity t x u)).toReal) := by
      have heq : (fun u ↦ (ENNReal.ofReal (ouRelDensity t x u)).toReal) = ouRelDensity t x := by
        ext u; exact ENNReal.toReal_ofReal (ouRelDensity_pos ht x u).le
      rw [heq]; exact continuous_ouRelDensity t x
    exact hcont.aestronglyMeasurable.smul (hh.aestronglyMeasurable.pow 2)
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp only [Pi.pow_apply]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (ouRelDensity_pos ht x u).le, Real.norm_eq_abs,
      abs_mul, abs_of_pos (ouRelDensity_pos ht x u), abs_of_nonneg (sq_nonneg (h u))]
    exact mul_le_mul_of_nonneg_right (ouRelDensity_le ht x u) (sq_nonneg (h u))

private lemma integrable_stdGaussianMehler {t : ℝ} (ht : 0 ≤ t) {h : E → ℝ}
    (hh : Integrable h (stdGaussian E)) :
    Integrable (stdGaussianMehler t h) (stdGaussian E) := by
  have hlaw : ouLaw (stdGaussian E) (ouSigma t) = stdGaussian E := by
    have h := ouLaw_ouLaw (stdGaussian E) zero_le_one le_rfl (ouSigma_nonneg t) (ouSigma_le_one t)
    simpa only [ouLaw_one, one_pow, sub_self, zero_mul, sub_zero, Real.sqrt_one] using h
  have hprod : Integrable (fun p : E × E ↦ h (Real.exp (-t) • p.1 + ouSigma t • p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
    have hcomp : (fun p : E × E ↦ h (Real.exp (-t) • p.1 + ouSigma t • p.2)) =
        h ∘ ouPerturb (ouSigma t) := by
      ext p; simp [ouPerturb_def, sqrt_one_sub_ouSigma_sq ht]
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_ouPerturb (ouSigma t)).aemeasurable).1 ?_
    · rw [← ouLaw_def, hlaw]; exact hh.aestronglyMeasurable
    · rw [← ouLaw_def, hlaw]; exact hh
  refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [stdGaussianMehler_def, ouSigma_def]

private lemma memLp_fderiv_apply_unit {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E)) {v : E} (hv : ‖v‖ = 1) :
    MemLp (fun y ↦ fderiv ℝ f y v) 2 (stdGaussian E) := by
  refine hdf_lp.mono'
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  calc ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f y‖ := by rw [hv, mul_one]

/-- Auxiliary Hermite-weighted Mehler integral `F_α(x) = ∫ u, g u * K_α(x, u) ∂stdGaussian E`. -/
private def ouHermiteIntegral {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E)
    (t : ℝ) (g : E → ℝ) (α : I → ℕ) (x : E) : ℝ :=
  ∫ u, g u * ouHermiteKernel b t α x u ∂stdGaussian E

private lemma ouHermiteIntegral_eq_integral_z {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (α : I → ℕ) (x : E) :
    ouHermiteIntegral b t g α x =
      ∫ z, g (Real.exp (-t) • x + ouSigma t • z) *
        hermiteProd α (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  let h : E → ℝ := fun u ↦ g u * hermiteProd α (fun j ↦ ⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t)
  have hchg := integral_comp_ouAffine_eq_integral_ouRelDensity ht x (h := h)
    (hg.aestronglyMeasurable.mul
      ((continuous_hermiteProd α).comp (continuous_pi fun j ↦ by fun_prop)).aestronglyMeasurable)
  rw [ouHermiteIntegral,
    show (fun u : E ↦ g u * ouHermiteKernel b t α x u) = fun u ↦ h u * ouRelDensity t x u from
      funext fun u ↦ by dsimp only [h, ouHermiteKernel]; ring,
    ← hchg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [h]; congr 2; ext j
  rw [add_sub_cancel_left, inner_smul_right, mul_div_cancel_left₀ _ hσ.ne']

private lemma ouHermiteIntegral_zero {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E)
    {t : ℝ} (ht : 0 < t) {g : E → ℝ} (hg : MemLp g 2 (stdGaussian E)) (x : E) :
    ouHermiteIntegral b t g 0 x = stdGaussianMehler t g x := by
  rw [ouHermiteIntegral_eq_integral_z b ht hg 0 x]
  simp only [hermiteProd_zero, mul_one, stdGaussianMehler_def, ouSigma_def]

private lemma integrable_mul_ouHermiteKernel {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (α : I → ℕ) (x : E) :
    Integrable (fun u ↦ g u * ouHermiteKernel b t α x u) (stdGaussian E) := by
  obtain ⟨C, _, hC⟩ := exists_ouHermiteKernel_ball_bound b ht α x
  refine ((hg.norm).integrable_mul
      ((memLp_one_add_norm_pow_stdGaussian (∑ j : I, α j)).const_mul C)).mono'
    (hg.aestronglyMeasurable.mul
      (((continuous_hermiteProd α).comp (continuous_pi fun j ↦ by fun_prop)).mul
        (continuous_ouRelDensity t x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x (Metric.mem_ball_self one_pos) u) (abs_nonneg _)

private lemma hasFDerivAt_ouHermiteIntegral {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (α : I → ℕ) (x : E) :
    HasFDerivAt (ouHermiteIntegral b t g α)
      (∑ j : I, (Real.exp (-t) / ouSigma t *
          ouHermiteIntegral b t g (Function.update α j (α j + 1)) x) •
        (innerSL ℝ (b j))) x := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  let F : E → E → ℝ := fun y u ↦ g u * ouHermiteKernel b t α y u
  let F' : E → E → (E →L[ℝ] ℝ) := fun y u ↦
    ∑ j : I, (Real.exp (-t) / ouSigma t *
      (g u * ouHermiteKernel b t (Function.update α j (α j + 1)) y u)) • innerSL ℝ (b j)
  choose Cj hCj_nn hCj using fun j : I ↦
    exists_ouHermiteKernel_ball_bound b ht (Function.update α j (α j + 1)) x
  let bound : E → ℝ := fun u ↦
    ∑ j : I, (Real.exp (-t) / ouSigma t * Cj j) *
      (|g u| * (1 + ‖u‖) ^ (∑ l : I, Function.update α j (α j + 1) l))
  have hF'_int : ∀ j : I, Integrable
      (fun u ↦ (Real.exp (-t) / ouSigma t *
        (g u * ouHermiteKernel b t (Function.update α j (α j + 1)) x u)) • innerSL ℝ (b j))
      (stdGaussian E) := fun j ↦
    ((integrable_mul_ouHermiteKernel b ht hg
      (Function.update α j (α j + 1)) x).const_mul _).smul_const (innerSL ℝ (b j))
  have hderiv : HasFDerivAt (fun y ↦ ∫ u, F y u ∂stdGaussian E)
      (∫ u, F' x u ∂stdGaussian E) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball x 1)
      (F := F) (F' := F') (bound := bound) (Metric.ball_mem_nhds x one_pos)
      (Filter.Eventually.of_forall fun y ↦
        (integrable_mul_ouHermiteKernel b ht hg α y).aestronglyMeasurable)
      (integrable_mul_ouHermiteKernel b ht hg α x)
      (integrable_finset_sum_aux Finset.univ fun j _ ↦ hF'_int j).aestronglyMeasurable
      ?_ (integrable_finset_sum_aux Finset.univ fun j _ ↦
        ((hg.norm).integrable_mul (memLp_one_add_norm_pow_stdGaussian _)).const_mul _) ?_
    · refine Filter.Eventually.of_forall fun u y hy ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hσ), abs_mul]
      have hnorm_inner : ‖innerSL ℝ (b j)‖ ≤ 1 := by rw [innerSL_apply_norm, b.orthonormal.1 j]
      have hbound_j := hCj j y hy u
      have hnn_j : 0 ≤ Real.exp (-t) / ouSigma t *
          (|g u| * (Cj j * (1 + ‖u‖) ^ (∑ l : I, Function.update α j (α j + 1) l))) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le hσ.le)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (hCj_nn j) (by positivity)))
      calc Real.exp (-t) / ouSigma t *
            (|g u| * |ouHermiteKernel b t (Function.update α j (α j + 1)) y u|) *
            ‖innerSL ℝ (b j)‖
          ≤ Real.exp (-t) / ouSigma t *
            (|g u| * (Cj j * (1 + ‖u‖) ^ (∑ l : I, Function.update α j (α j + 1) l))) * 1 := by
            gcongr
        _ = (Real.exp (-t) / ouSigma t * Cj j) *
            (|g u| * (1 + ‖u‖) ^ (∑ l : I, Function.update α j (α j + 1) l)) := by ring
    · refine Filter.Eventually.of_forall fun u y _ ↦
        ((hasFDerivAt_ouHermiteKernel b ht α y u).const_mul (g u)).congr_fderiv ?_
      ext v
      simp only [F', smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_eq : ∫ u, F' x u ∂stdGaussian E =
      ∑ j : I, (Real.exp (-t) / ouSigma t *
        ouHermiteIntegral b t g (Function.update α j (α j + 1)) x) • innerSL ℝ (b j) := by
    dsimp only [F']
    rw [integral_finset_sum_aux Finset.univ fun j _ ↦ hF'_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, integral_const_mul, ouHermiteIntegral]
  rwa [hint_eq] at hderiv

private lemma contDiff_nat_ouHermiteIntegral {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (n : ℕ) :
    ∀ α : I → ℕ, ContDiff ℝ n (ouHermiteIntegral b t g α) := by
  classical
  induction n with
  | zero =>
    intro α
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_ouHermiteIntegral b ht hg α x).continuousAt
  | succ n ih =>
    intro α
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_ouHermiteIntegral b ht hg α x).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show fderiv ℝ (ouHermiteIntegral b t g α) =
        fun x ↦ ∑ j : I, (Real.exp (-t) / ouSigma t *
          ouHermiteIntegral b t g (Function.update α j (α j + 1)) x) • innerSL ℝ (b j) from
      funext fun x ↦ (hasFDerivAt_ouHermiteIntegral b ht hg α x).fderiv]
    exact ContDiff.sum (𝕜 := ℝ) (s := (Finset.univ : Finset I)) fun j _ ↦
      (contDiff_const.mul (ih (Function.update α j (α j + 1)))).smul
        (contDiff_const : ContDiff ℝ n fun _ : E ↦ innerSL ℝ (b j))

private lemma contDiff_infty_ouHermiteIntegral {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (α : I → ℕ) :
    ContDiff ℝ ∞ (ouHermiteIntegral b t g α) :=
  contDiff_infty.2 fun n ↦ contDiff_nat_ouHermiteIntegral b ht hg n α

/-- Multi-index counting occurrences of each coordinate in a tuple `r : Fin m → I`. -/
private def tupleMultiIndex {I : Type*} [DecidableEq I] {m : ℕ} (r : Fin m → I) (j : I) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ r a = j).card

private lemma tupleMultiIndex_zero {I : Type*} [DecidableEq I] (r : Fin 0 → I) :
    tupleMultiIndex r = 0 := by ext j; simp [tupleMultiIndex]

private lemma tupleMultiIndex_succ_last {I : Type*} [DecidableEq I] {m : ℕ}
    (r : Fin (m + 1) → I) :
    tupleMultiIndex r =
      Function.update (tupleMultiIndex (fun a : Fin m ↦ r a.castSucc))
        (r (Fin.last m))
        (tupleMultiIndex (fun a : Fin m ↦ r a.castSucc) (r (Fin.last m)) + 1) := by
  ext j
  by_cases hj : j = r (Fin.last m)
  · subst hj; simp only [tupleMultiIndex, Function.update_self]
    rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; simp
  · simp only [tupleMultiIndex, Function.update_of_ne hj]
    rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; simp [Ne.symm hj]

private lemma tupleMultiIndex_succ_zero {I : Type*} [DecidableEq I] {m : ℕ}
    (r : Fin (m + 1) → I) :
    tupleMultiIndex r =
      Function.update (tupleMultiIndex (fun a : Fin m ↦ r a.succ))
        (r 0)
        (tupleMultiIndex (fun a : Fin m ↦ r a.succ) (r 0) + 1) := by
  ext j
  by_cases hj : j = r 0
  · subst hj; simp only [tupleMultiIndex, Function.update_self]
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]; simp [add_comm]
  · simp only [tupleMultiIndex, Function.update_of_ne hj]
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]; simp [Ne.symm hj]

private lemma iteratedFDeriv_ouHermiteIntegral {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (m : ℕ) :
    ∀ (α : I → ℕ) (x : E) (r : Fin m → I),
      iteratedFDeriv ℝ m (ouHermiteIntegral b t g α) x (fun a ↦ b (r a)) =
        (Real.exp (-t) / ouSigma t) ^ m *
          ouHermiteIntegral b t g (fun j ↦ α j + tupleMultiIndex r j) x := by
  induction m with
  | zero => intro α x r; simp [tupleMultiIndex_zero]
  | succ m ih =>
    intro α x r
    rw [iteratedFDeriv_succ_apply_right]
    let v₀ : E := b (r (Fin.last m))
    let evalCLM : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₀
    have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ (ouHermiteIntegral b t g α)) x :=
      ((contDiff_infty_ouHermiteIntegral b ht hg α).fderiv_right (by simp)).contDiffAt
    have hcomp := evalCLM.iteratedFDeriv_comp_left hcd_fderiv (i := m) (by simp)
    have heval_eq : ((iteratedFDeriv ℝ m (fderiv ℝ (ouHermiteIntegral b t g α)) x)
        (Fin.init fun a ↦ b (r a))) v₀ =
        iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ (ouHermiteIntegral b t g α) y v₀) x
          (Fin.init fun a ↦ b (r a)) := by
      simpa [evalCLM, Function.comp_def] using
        (congrArg (fun M ↦ M (Fin.init fun a ↦ b (r a))) hcomp).symm
    rw [heval_eq]
    have hfun_eq : (fun y ↦ fderiv ℝ (ouHermiteIntegral b t g α) y v₀) =
        (Real.exp (-t) / ouSigma t) •
          ouHermiteIntegral b t g
            (Function.update α (r (Fin.last m)) (α (r (Fin.last m)) + 1)) := by
      ext y
      rw [(hasFDerivAt_ouHermiteIntegral b ht hg α y).fderiv]
      simp only [Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, v₀]
      rw [Finset.sum_eq_single (r (Fin.last m))]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
      · intro j _ hne; rw [b.orthonormal.2 hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfun_eq, iteratedFDeriv_const_smul_apply
      ((contDiff_infty_ouHermiteIntegral b ht hg _).contDiffAt.of_le (by simp)), smul_apply]
    have hinit : (Fin.init fun a : Fin (m + 1) ↦ b (r a)) =
        fun a : Fin m ↦ b (r a.castSucc) := rfl
    rw [hinit, ih (Function.update α (r (Fin.last m)) (α (r (Fin.last m)) + 1)) x
      (fun a : Fin m ↦ r a.castSucc)]
    have hidx : (fun j ↦ Function.update α (r (Fin.last m)) (α (r (Fin.last m)) + 1) j +
          tupleMultiIndex (fun a : Fin m ↦ r a.castSucc) j) =
        fun j ↦ α j + tupleMultiIndex r j := by
      ext j
      rw [tupleMultiIndex_succ_last r]
      by_cases hj : j = r (Fin.last m)
      · subst hj; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hj]
    rw [hidx, smul_eq_mul, ← mul_assoc, pow_succ']

/-! ### First-order derivative commutation under $C^1 \cap H^1(\gamma)$ -/

private lemma fderiv_stdGaussianMehler_eq_of_memLp {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E)) (x v : E) :
    fderiv ℝ (stdGaussianMehler t f) x v =
      Real.exp (-t) * stdGaussianMehler t (fun y ↦ fderiv ℝ f y v) x := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  set d : ℕ := Module.finrank ℝ E
  let φγ : E → ℝ := fun u ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)
  have hκ_eq : ∀ u : E, ouKernelPDF (ouSigma t) u x = φγ u * ouRelDensity t x u := fun u ↦ by
    rw [ouKernelPDF_of_pos hσ, sqrt_one_sub_ouSigma_sq ht.le]
    exact ouKernelPDF_eq_stdGaussianPDF_mul_ouRelDensity ht x u
  let F : E → ℝ := fun u ↦ f u * ouKernelPDF (ouSigma t) u x
  have hF_grad : ∀ u : E, HasGradientAt F
      (ouKernelPDF (ouSigma t) u x • ∇ f u -
        (f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2) • (u - Real.exp (-t) • x)) u := by
    intro u
    have hκ_fd := hasGradientAt_ouKernelPDF_left hσ u x
    rw [sqrt_one_sub_ouSigma_sq ht.le] at hκ_fd
    convert ((hf.differentiable one_ne_zero u).hasFDerivAt.mul hκ_fd).hasGradientAt using 1
    simp only [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    change ouKernelPDF (ouSigma t) u x • ∇ f u - _ =
      f u • (ouKernelPDF (ouSigma t) u x • -(ouSigma t ^ 2)⁻¹ • (u - Real.exp (-t) • x)) +
        ouKernelPDF (ouSigma t) u x • ∇ f u
    rw [smul_smul, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]; congr 2; ring
  have hF_grad_eq : ∇ F = fun u ↦ ouKernelPDF (ouSigma t) u x • ∇ f u -
      (f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2) • (u - Real.exp (-t) • x) := by
    ext u; exact (hF_grad u).gradient
  have hF_int : Integrable F volume := by
    rw [show F = fun u ↦ φγ u • (f u * ouRelDensity t x u) by
      ext u; simp [F, hκ_eq u, smul_eq_mul]; ring, ← integrable_stdGaussian_iff_volume]
    refine ((hf_lp.integrable one_le_two).norm.const_mul
      ((ouSigma t ^ d)⁻¹ * Real.exp (‖x‖ ^ 2 / 2))).mono'
      (hf_lp.aestronglyMeasurable.mul (continuous_ouRelDensity t x).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ouRelDensity_pos ht x u), mul_comm]
    exact mul_le_mul_of_nonneg_right (ouRelDensity_le ht x u) (abs_nonneg _)
  have hterm1_int : Integrable (fun u ↦ ouKernelPDF (ouSigma t) u x • ∇ f u) volume := by
    rw [show (fun u ↦ ouKernelPDF (ouSigma t) u x • ∇ f u) =
        fun u ↦ φγ u • (ouRelDensity t x u • ∇ f u) by ext u; rw [hκ_eq u, mul_smul],
      ← integrable_stdGaussian_iff_volume]
    have hgrad_cont : Continuous (∇ f) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    refine ((hdf_lp.integrable one_le_two).norm.const_mul
      ((ouSigma t ^ d)⁻¹ * Real.exp (‖x‖ ^ 2 / 2))).mono'
      ((continuous_ouRelDensity t x).smul hgrad_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (ouRelDensity_pos ht x u).le,
      Real.norm_of_nonneg (norm_nonneg _),
      show ‖∇ f u‖ = ‖fderiv ℝ f u‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map _]
    exact mul_le_mul_of_nonneg_right (ouRelDensity_le ht x u) (norm_nonneg _)
  have hterm2_int : Integrable
      (fun u ↦ (f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2) • (u - Real.exp (-t) • x))
      volume := by
    rw [show (fun u ↦ (f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2) •
          (u - Real.exp (-t) • x)) = fun u ↦ φγ u •
            ((f u * ouRelDensity t x u * (ouSigma t ^ 2)⁻¹) • (u - Real.exp (-t) • x)) by
        ext u; rw [hκ_eq u, smul_smul]; congr 1; ring,
      ← integrable_stdGaussian_iff_volume]
    let M₁ : ℝ := ((ouSigma t ^ d)⁻¹ * Real.exp (‖x‖ ^ 2 / 2) / ouSigma t ^ 2) *
        max 1 (Real.exp (-t) * ‖x‖)
    refine ((hf_lp.norm).integrable_mul
      ((memLp_one_add_norm_pow_stdGaussian 1).const_mul M₁)).mono'
      (((hf_lp.aestronglyMeasurable.mul
        (continuous_ouRelDensity t x).aestronglyMeasurable).mul_const _).smul (by fun_prop))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ouRelDensity_pos ht x u),
      abs_of_pos (inv_pos.2 (sq_pos_of_pos hσ)), pow_one, Real.norm_eq_abs]
    have hsub_le : ‖u - Real.exp (-t) • x‖ ≤ max 1 (Real.exp (-t) * ‖x‖) * (1 + ‖u‖) := by
      have h1 : ‖u - Real.exp (-t) • x‖ ≤ ‖u‖ + Real.exp (-t) * ‖x‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
      nlinarith [norm_nonneg u, le_max_left 1 (Real.exp (-t) * ‖x‖),
        le_max_right 1 (Real.exp (-t) * ‖x‖)]
    have hρ_le := ouRelDensity_le ht x u
    calc |f u| * ouRelDensity t x u * (ouSigma t ^ 2)⁻¹ * ‖u - Real.exp (-t) • x‖
        ≤ |f u| * ((ouSigma t ^ d)⁻¹ * Real.exp (‖x‖ ^ 2 / 2)) * (ouSigma t ^ 2)⁻¹ *
            (max 1 (Real.exp (-t) * ‖x‖) * (1 + ‖u‖)) := by gcongr
      _ = |f u| * (M₁ * (1 + ‖u‖)) := by dsimp only [M₁]; ring
  have hgrad_int : Integrable (∇ F) volume := by rw [hF_grad_eq]; exact hterm1_int.sub hterm2_int
  have hinner_zero : ∫ u, ⟪∇ F u, v⟫_ℝ ∂volume = 0 := by
    have h1 := ((innerSL ℝ v).integral_comp_comm hgrad_int).symm
    simp only [innerSL_apply_apply] at h1
    rw [show (fun u ↦ ⟪∇ F u, v⟫_ℝ) = fun u ↦ ⟪v, ∇ F u⟫_ℝ from funext fun _ ↦ real_inner_comm _ _,
      ← h1, integral_gradient_eq_zero_of_integrable (fun u ↦ (hF_grad u).differentiableAt) hF_int
        hgrad_int, inner_zero_right]
  have hgf : ∀ u : E, ⟪∇ f u, v⟫_ℝ = fderiv ℝ f u v := fun u ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := v) (y := fderiv ℝ f u)
  have hsplit : ∫ u, ⟪∇ F u, v⟫_ℝ ∂volume =
      (∫ u, ouKernelPDF (ouSigma t) u x * fderiv ℝ f u v ∂volume) -
        ∫ u, f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2 *
          ⟪u - Real.exp (-t) • x, v⟫_ℝ ∂volume := by
    rw [show (fun u ↦ ⟪∇ F u, v⟫_ℝ) = fun u ↦ ouKernelPDF (ouSigma t) u x * fderiv ℝ f u v -
        f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2 * ⟪u - Real.exp (-t) • x, v⟫_ℝ by
      ext u; rw [hF_grad_eq, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial, hgf u]]
    refine integral_sub
      (((innerSL ℝ v).integrable_comp hterm1_int).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [Function.comp_apply]
        rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, hgf u]))
      (((innerSL ℝ v).integrable_comp hterm2_int).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [Function.comp_apply]
        rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]))
  have hibp_gauss : ∫ u, fderiv ℝ f u v * ouRelDensity t x u ∂stdGaussian E =
      (ouSigma t ^ 2)⁻¹ *
        ∫ u, f u * ⟪u - Real.exp (-t) • x, v⟫_ℝ * ouRelDensity t x u ∂stdGaussian E := by
    have hibp_vol : ∫ u, ouKernelPDF (ouSigma t) u x * fderiv ℝ f u v ∂volume =
        ∫ u, f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2 *
          ⟪u - Real.exp (-t) • x, v⟫_ℝ ∂volume := by linarith
    have hl : ∫ u, ouKernelPDF (ouSigma t) u x * fderiv ℝ f u v ∂volume =
        ∫ u, fderiv ℝ f u v * ouRelDensity t x u ∂stdGaussian E := by
      rw [integral_stdGaussian_eq_volume]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [hκ_eq u]; dsimp only [φγ]; ring)
    have hr : ∫ u, f u * ouKernelPDF (ouSigma t) u x / ouSigma t ^ 2 *
          ⟪u - Real.exp (-t) • x, v⟫_ℝ ∂volume = (ouSigma t ^ 2)⁻¹ *
          ∫ u, f u * ⟪u - Real.exp (-t) • x, v⟫_ℝ * ouRelDensity t x u ∂stdGaussian E := by
      rw [integral_stdGaussian_eq_volume, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [hκ_eq u]; dsimp only [φγ]; ring)
    rw [← hl, ← hr, hibp_vol]
  let b := stdOrthonormalBasis ℝ E
  rw [show stdGaussianMehler t f = ouHermiteIntegral b t f 0 from
      funext fun y ↦ (ouHermiteIntegral_zero b ht hf_lp y).symm,
    (hasFDerivAt_ouHermiteIntegral b ht hf_lp 0 x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    Pi.zero_apply, zero_add]
  have hkernel_one : ∀ (j : Fin d) (u : E),
      ouHermiteKernel b t (Function.update 0 j 1) x u =
        (⟪b j, u - Real.exp (-t) • x⟫_ℝ / ouSigma t) * ouRelDensity t x u := fun j u ↦ by
    have hupd : Function.update (0 : Fin d → ℕ) j 1 = Pi.single j 1 := by
      ext l; by_cases hlj : l = j
      · subst hlj; simp
      · simp [Function.update_of_ne hlj, Pi.single_eq_of_ne hlj]
    unfold ouHermiteKernel; rw [hupd, hermiteProd_single, Polynomial.hermite_one, aeval_X]
  have hfderiv_eq :
      ∑ j : Fin d, Real.exp (-t) / ouSigma t * ouHermiteIntegral b t f (Function.update 0 j 1) x *
          ⟪b j, v⟫_ℝ =
        Real.exp (-t) * ((ouSigma t ^ 2)⁻¹ *
          ∫ u, f u * ⟪u - Real.exp (-t) • x, v⟫_ℝ * ouRelDensity t x u ∂stdGaussian E) := by
    have hterm_eq : ∀ j : Fin d, Real.exp (-t) / ouSigma t *
          ouHermiteIntegral b t f (Function.update 0 j 1) x * ⟪b j, v⟫_ℝ =
        ∫ u, Real.exp (-t) / ouSigma t ^ 2 *
          (f u * (⟪b j, u - Real.exp (-t) • x⟫_ℝ * ⟪b j, v⟫_ℝ) * ouRelDensity t x u)
          ∂stdGaussian E := fun j ↦ by
      rw [mul_right_comm, ouHermiteIntegral, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [hkernel_one j u]; field_simp [hσ.ne'])
    have hint_j : ∀ j : Fin d, Integrable (fun u ↦ Real.exp (-t) / ouSigma t ^ 2 *
        (f u * (⟪b j, u - Real.exp (-t) • x⟫_ℝ * ⟪b j, v⟫_ℝ) * ouRelDensity t x u))
        (stdGaussian E) := fun j ↦
      ((integrable_mul_ouHermiteKernel b ht hf_lp (Function.update 0 j 1) x).const_mul
        (Real.exp (-t) / ouSigma t * ⟪b j, v⟫_ℝ)).congr (Filter.Eventually.of_forall fun u ↦ by
          dsimp only; rw [hkernel_one j u]; field_simp [hσ.ne'])
    simp_rw [hterm_eq]
    rw [← integral_finset_sum_aux Finset.univ fun j _ ↦ hint_j j, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hparseval : ∑ j : Fin d, ⟪b j, u - Real.exp (-t) • x⟫_ℝ * ⟪b j, v⟫_ℝ =
        ⟪u - Real.exp (-t) • x, v⟫_ℝ := by
      simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (u - Real.exp (-t) • x) v
    dsimp only
    calc ∑ j : Fin d, Real.exp (-t) / ouSigma t ^ 2 *
            (f u * (⟪b j, u - Real.exp (-t) • x⟫_ℝ * ⟪b j, v⟫_ℝ) * ouRelDensity t x u)
        = (Real.exp (-t) / ouSigma t ^ 2 * (f u * ouRelDensity t x u)) *
            ∑ j : Fin d, ⟪b j, u - Real.exp (-t) • x⟫_ℝ * ⟪b j, v⟫_ℝ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = Real.exp (-t) * (ouSigma t ^ 2)⁻¹ *
            (f u * ⟪u - Real.exp (-t) • x, v⟫_ℝ * ouRelDensity t x u) := by rw [hparseval]; ring
  rw [hfderiv_eq, ← hibp_gauss, ← integral_comp_ouAffine_eq_integral_ouRelDensity ht x
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)]
  simp only [stdGaussianMehler_def, ouSigma_def]

/-! ### Multinomial fiber counting, Bessel inequality, and multilinear Hilbert--Schmidt bound -/

private lemma card_filter_tupleMultiIndex_mul_prod_factorial {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) :
    ∀ α : I → ℕ, ∑ j : I, α j = m →
      (Finset.univ.filter fun r : Fin m → I ↦ tupleMultiIndex r = α).card *
        ∏ j : I, (α j).factorial = m.factorial := by
  induction m with
  | zero =>
    intro α hα
    have hα0 : α = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα.le)
    subst hα0
    rw [show (Finset.univ.filter fun r : Fin 0 → I ↦ tupleMultiIndex r = 0) = Finset.univ by
      ext r; simp [tupleMultiIndex_zero], Finset.card_univ, Fintype.card_unique]; simp
  | succ m ih =>
    intro α hα
    let S : Finset (Fin (m + 1) → I) :=
      Finset.univ.filter fun r : Fin (m + 1) → I ↦ tupleMultiIndex r = α
    have hpart : S.card = ∑ j₀ : I, (S.filter fun r ↦ r 0 = j₀).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext r; simp
      · intro i _ j _ hij
        refine Finset.disjoint_left.2 fun r hr1 hr2 ↦ hij ?_
        rw [Finset.mem_filter] at hr1 hr2; rw [← hr1.2, hr2.2]
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ j₀ : I,
        (S.filter fun r ↦ r 0 = j₀).card * ∏ j : I, (α j).factorial = α j₀ * m.factorial := by
      intro j₀
      cases hαj : α j₀ with
      | zero =>
        have hempty : S.filter (fun r ↦ r 0 = j₀) = ∅ := Finset.eq_empty_iff_forall_notMem.2
          fun r hr ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hr
            have hcount : 0 < tupleMultiIndex r j₀ :=
              Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.2⟩⟩
            rw [hr.1.2, hαj] at hcount; exact Nat.lt_irrefl 0 hcount
        rw [hempty, Finset.card_empty, zero_mul, zero_mul]
      | succ c =>
        let α' : I → ℕ := Function.update α j₀ c
        have hsum' : ∑ j : I, α' j = m := by
          have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
          have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j₀)
          have heq : ∑ j ∈ Finset.univ.erase j₀, α' j = ∑ j ∈ Finset.univ.erase j₀, α j :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          have h2' : c + ∑ j ∈ Finset.univ.erase j₀, α j = ∑ j : I, α' j := by
            rw [← heq]; simpa only [α', Function.update_self] using h2
          omega
        have hcard_eq : (S.filter fun r ↦ r 0 = j₀).card =
            (Finset.univ.filter fun r' : Fin m → I ↦ tupleMultiIndex r' = α').card := by
          refine Finset.card_bij (fun r _ ↦ fun a : Fin m ↦ r a.succ) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter, Finset.mem_filter] at hr
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have hupd := tupleMultiIndex_succ_zero r
            rw [hr.1.2, hr.2] at hupd
            ext j
            by_cases hj : j = j₀
            · subst hj; have hval := congrFun hupd j
              simp only [Function.update_self] at hval; simp only [α', Function.update_self]; omega
            · have hval := congrFun hupd j
              simp only [Function.update_of_ne hj] at hval
              simp only [α', Function.update_of_ne hj]; exact hval.symm
          · intro r₁ hr₁ r₂ hr₂ heq
            rw [Finset.mem_filter] at hr₁ hr₂
            ext a; refine Fin.cases ?_ (fun b ↦ congrFun heq b) a; rw [hr₁.2, hr₂.2]
          · intro r' hr'
            rw [Finset.mem_filter] at hr'
            refine ⟨Fin.cons (α := fun _ ↦ I) j₀ r', ?_, by ext a; simp⟩
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [tupleMultiIndex_succ_zero,
              show (fun a : Fin m ↦ Fin.cons (α := fun _ ↦ I) j₀ r' a.succ) = r' by ext a; simp,
              hr'.2]
            ext j; by_cases hj : j = j₀
            · subst hj; simp [α', hαj]
            · simp [α', Function.update_of_ne hj]
        have hprod_eq : ∏ j : I, (α j).factorial = (c + 1) * ∏ j : I, (α' j).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            Finset.prod_congr rfl (g := fun j ↦ (α' j).factorial) fun j hj ↦ by
              simp [α', Function.update_of_ne (Finset.ne_of_mem_erase hj)],
            hαj, Nat.factorial_succ]
          simp only [α', Function.update_self]; ring
        rw [hcard_eq, hprod_eq, ← mul_assoc, mul_comm _ (c + 1), mul_assoc, ih α' hsum']
    simp_rw [hterm, ← Finset.sum_mul, hα, Nat.factorial_succ]

private def orthonormalBasisMeasurableEquiv {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) : (I → ℝ) ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (I → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_orthonormalBasis_toLp {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    MeasurePreserving (orthonormalBasisMeasurableEquiv b)
      (Measure.pi fun _ : I ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) (stdGaussian E) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ))
      (Measure.pi fun _ : I ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))
      (stdGaussian (EuclideanSpace ℝ I)) :=
    ⟨(MeasurableEquiv.toLp 2 (I → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving b.repr.symm.toHomeomorph.toMeasurableEquiv
      (stdGaussian (EuclideanSpace ℝ I)) (stdGaussian E) :=
    ⟨b.repr.symm.continuous.measurable, stdGaussian_map b.repr.symm⟩
  exact h2.comp h1

private lemma sum_sq_integral_mul_hermiteProd_le {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {h : E → ℝ}
    (hh : MemLp h 2 (stdGaussian E)) (m : ℕ) (x : E) :
    ∑ r : Fin m → I,
        (∫ z, h (Real.exp (-t) • x + ouSigma t • z) *
          hermiteProd (tupleMultiIndex r) (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E) ^ 2 ≤
      (m.factorial : ℝ) * stdGaussianMehler t (fun y ↦ h y ^ 2) x := by
  let γI : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let e : (I → ℝ) ≃ᵐ E := orthonormalBasisMeasurableEquiv b
  have hmp : MeasurePreserving e γI (stdGaussian E) := measurePreserving_orthonormalBasis_toLp b
  let H : E → ℝ := fun z ↦ h (Real.exp (-t) • x + ouSigma t • z)
  have hHφ_lp : MemLp (H ∘ e) 2 γI :=
    (memLp_comp_ouAffine_of_memLp ht x hh).comp_measurePreserving hmp
  let v : Lp ℝ 2 γI := hHφ_lp.toLp (H ∘ e)
  have hinner_coord : ∀ (y : I → ℝ) (j : I), ⟪b j, e y⟫_ℝ = y j := fun y j ↦ by
    change ⟪b j, b.repr.symm (WithLp.toLp 2 y)⟫_ℝ = y j
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hint_eq : ∀ α : I → ℕ,
      (∫ z, H z * hermiteProd α (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E) ^ 2 =
        (∏ j : I, ((α j).factorial : ℝ)) *
          ((TauCeti.gaussianHermitePiBasis ℝ I).repr v α) ^ 2 := by
    intro α
    have hchg : ∫ z, H z * hermiteProd α (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E =
        ∫ y, (H ∘ e) y * hermiteProd α y ∂γI := by
      rw [← hmp.integral_comp' (g := fun z ↦ H z * hermiteProd α (fun j ↦ ⟪b j, z⟫_ℝ))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp_rw [Function.comp_apply, hinner_coord])
    have hrepr : (TauCeti.gaussianHermitePiBasis ℝ I).repr v α =
        (∫ y, (H ∘ e) y * hermiteProd α y ∂γI) /
          Real.sqrt (∏ j : I, ((α j).factorial : ℝ)) := by
      rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [hHφ_lp.coeFn_toLp] with y hy
      rw [hy, hermitePiFun_eq_hermiteProd_div_sqrt_factorial, div_mul_eq_mul_div,
        mul_comm (hermiteProd α _)]
    have hprod_pos : (0 : ℝ) < ∏ j : I, ((α j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.2 (Nat.factorial_pos _)
    rw [hchg, hrepr, div_pow, Real.sq_sqrt hprod_pos.le, mul_div_cancel₀ _ hprod_pos.ne']
  change ∑ r : Fin m → I,
      (∫ z, H z * hermiteProd (tupleMultiIndex r) (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E) ^ 2 ≤ _
  simp_rw [hint_eq]
  let Sm : Finset (I → ℕ) := Finset.univ.image (tupleMultiIndex (I := I) (m := m))
  have hgroup :
      ∑ r : Fin m → I, (∏ j : I, ((tupleMultiIndex r j).factorial : ℝ)) *
          ((TauCeti.gaussianHermitePiBasis ℝ I).repr v (tupleMultiIndex r)) ^ 2 =
        (m.factorial : ℝ) * ∑ α ∈ Sm, ((TauCeti.gaussianHermitePiBasis ℝ I).repr v α) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := tupleMultiIndex) (t := Sm)
      (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.1 hα
    have hsum_deg : ∑ j : I, tupleMultiIndex r₀ j = m := by
      simp only [tupleMultiIndex]
      rw [← Finset.card_biUnion]
      · have huniv : Finset.univ.biUnion
            (fun j : I ↦ Finset.univ.filter fun a : Fin m ↦ r₀ a = j) = Finset.univ := by
          ext a; simp
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        refine Finset.disjoint_left.2 fun a ha1 ha2 ↦ hij ?_
        rw [Finset.mem_filter] at ha1 ha2; rw [← ha1.2, ha2.2]
    have hcount_real :
        ((Finset.univ.filter fun r : Fin m → I ↦ tupleMultiIndex r = tupleMultiIndex r₀).card : ℝ) *
          (∏ j : I, ((tupleMultiIndex r₀ j).factorial : ℝ)) = (m.factorial : ℝ) := by
      exact_mod_cast card_filter_tupleMultiIndex_mul_prod_factorial m (tupleMultiIndex r₀) hsum_deg
    rw [hcount_real]
  rw [hgroup]
  have hbessel : ∑ α ∈ Sm, ((TauCeti.gaussianHermitePiBasis ℝ I).repr v α) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [HilbertBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      (TauCeti.gaussianHermitePiBasis ℝ I).orthonormal.sum_inner_products_le (s := Sm) v
  have hnorm_sq : ‖v‖ ^ 2 = stdGaussianMehler t (fun y ↦ h y ^ 2) x := by
    have h1 : ‖v‖ ^ 2 = ∫ y, H (e y) ^ 2 ∂γI := by
      rw [Lp.norm_toLp, hHφ_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have htoReal2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [htoReal2, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div, ← Real.sqrt_eq_rpow]
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      rfl
    rw [h1, hmp.integral_comp' (g := fun z ↦ H z ^ 2)]
    simp only [H, stdGaussianMehler_def, ouSigma_def]
  rw [← hnorm_sq]
  exact mul_le_mul_of_nonneg_left hbessel (Nat.cast_nonneg _)

private lemma integral_sq_le_of_pointwise_mehler {t : ℝ} (ht : 0 ≤ t) (C : ℝ)
    {φ h : E → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hh_int : Integrable h (stdGaussian E))
    (hpt : ∀ x, φ x ≤ C * stdGaussianMehler t h x) :
    ∫ x, φ x ∂stdGaussian E ≤ C * ∫ y, h y ∂stdGaussian E := by
  have hmehler_int : Integrable (stdGaussianMehler t h) (stdGaussian E) :=
    integrable_stdGaussianMehler ht hh_int
  have hφ_int : Integrable φ (stdGaussian E) :=
    (hmehler_int.const_mul C).mono' hφ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hφ_nn x)]; exact hpt x)
  calc ∫ x, φ x ∂stdGaussian E
      ≤ ∫ x, C * stdGaussianMehler t h x ∂stdGaussian E :=
        integral_mono hφ_int (hmehler_int.const_mul C) hpt
    _ = C * ∫ x, stdGaussianMehler t h x ∂stdGaussian E := integral_const_mul C _
    _ = C * ∫ y, h y ∂stdGaussian E := by rw [integral_stdGaussianMehler_eq ht hh_int]

end MeasureAndCalculus

section MultilinearBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuousMultilinearMap_opNorm_sq_le_sum_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ) :
    ‖M‖ ^ 2 ≤ ∑ r : Fin m → I, (M (fun a ↦ b (r a))) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ r : Fin m → I, (M (fun a ↦ b (r a))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  suffices h : ‖M‖ ≤ Real.sqrt (∑ r : Fin m → I, (M (fun a ↦ b (r a))) ^ 2) by
    exact (pow_le_pow_left₀ (norm_nonneg M) h 2).trans_eq (Real.sq_sqrt hsum_nn)
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  have hexpand : M v = ∑ r : Fin m → I, (∏ a : Fin m, ⟪b (r a), v a⟫_ℝ) * M (fun a ↦ b (r a)) := by
    conv_lhs => rw [show v = fun a ↦ ∑ i ∈ Finset.univ, ⟪b i, v a⟫_ℝ • b i from
      funext fun a ↦ (b.sum_repr' (v a)).symm]
    change M.toMultilinearMap (fun a ↦ ∑ i ∈ Finset.univ, ⟪b i, v a⟫_ℝ • b i) = _
    rw [M.toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change M (fun a ↦ ⟪b (r a), v a⟫_ℝ • b (r a)) = _; rw [M.map_smul_univ, smul_eq_mul]
  have hsq : (M v) ^ 2 ≤
      (∑ r : Fin m → I, (M (fun a ↦ b (r a))) ^ 2) * (∏ a : Fin m, ‖v a‖) ^ 2 := by
    rw [hexpand]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r : Fin m → I ↦ ∏ a : Fin m, ⟪b (r a), v a⟫_ℝ)
      (fun r : Fin m → I ↦ M (fun a ↦ b (r a)))
    have hprod_sum : ∑ r : Fin m → I, (∏ a : Fin m, ⟪b (r a), v a⟫_ℝ) ^ 2 =
        (∏ a : Fin m, ‖v a‖) ^ 2 := by
      simp_rw [← Finset.prod_pow]
      rw [← Fintype.prod_sum (fun (a : Fin m) (i : I) ↦ ⟪b i, v a⟫_ℝ ^ 2)]
      simp_rw [b.sum_sq_inner_right]
    rwa [hprod_sum, mul_comm] at hcs
  have hprod_nn : 0 ≤ ∏ a : Fin m, ‖v a‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul hsum_nn, Real.sqrt_sq hprod_nn])

end MultilinearBound

end Helpers

/-! ### Smoothness and multivariate Mehler integration-by-parts formulas -/

section SmoothnessAndIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **$C^\infty$ smoothing of the Ornstein--Uhlenbeck semigroup**: for every `t > 0` and
`g ∈ L²(stdGaussian E)`, `stdGaussianMehler t g` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_stdGaussianMehler {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) :
    ContDiff ℝ ∞ (stdGaussianMehler t g) := by
  let b := stdOrthonormalBasis ℝ E
  rw [show stdGaussianMehler t g = ouHermiteIntegral b t g 0 from
    funext fun x ↦ (ouHermiteIntegral_zero b ht hg x).symm]
  exact contDiff_infty_ouHermiteIntegral b ht hg 0

/-- **Multivariate Mehler integration-by-parts formula**: for `t > 0`, `g ∈ L²(stdGaussian E)`,
an orthonormal basis `b : OrthonormalBasis I ℝ E`, and any tuple `r : Fin m → I`,
`iteratedFDeriv ℝ m (stdGaussianMehler t g) x (fun a ↦ b (r a))` equals
`(exp (-t) / ouSigma t) ^ m * ∫ z, g (exp (-t) • x + ouSigma t • z) * hermiteProd α (b^* z) ∂γ`,
where `α j = #{a : Fin m | r a = j}`. -/
theorem iteratedFDeriv_stdGaussianMehler_eq_hermiteProd {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {g : E → ℝ}
    (hg : MemLp g 2 (stdGaussian E)) (m : ℕ) (x : E) (r : Fin m → I) :
    iteratedFDeriv ℝ m (stdGaussianMehler t g) x (fun a ↦ b (r a)) =
      (Real.exp (-t) / ouSigma t) ^ m *
        ∫ z, g (Real.exp (-t) • x + ouSigma t • z) *
          hermiteProd (fun j ↦ (Finset.univ.filter fun a : Fin m ↦ r a = j).card)
            (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E := by
  rw [show stdGaussianMehler t g = ouHermiteIntegral b t g 0 from
      funext fun y ↦ (ouHermiteIntegral_zero b ht hg y).symm,
    iteratedFDeriv_ouHermiteIntegral b ht hg m 0 x r, ouHermiteIntegral_eq_integral_z b ht hg]
  simp only [Pi.zero_apply, zero_add, tupleMultiIndex]

/-- **First-derivative shifted multivariate Mehler integration-by-parts formula**: for `t > 0`,
`f ∈ C¹(E)` with `f ∈ L²(stdGaussian E)` and `‖fderiv ℝ f ·‖ ∈ L²(stdGaussian E)`, an orthonormal
basis `b : OrthonormalBasis I ℝ E`, and any tuple `r : Fin (k + 1) → I`,
`iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r a))` equals
`exp (-t) * (exp (-t) / ouSigma t) ^ k * ∫ z, fderiv ℝ f (exp (-t) • x + ouSigma t • z) (b (r 0))
  * hermiteProd α' (b^* z) ∂γ`, where `α' j = #{a : Fin k | r a.succ = j}`. -/
theorem iteratedFDeriv_stdGaussianMehler_succ_eq_fderiv_hermiteProd {I : Type*} [Fintype I]
    [DecidableEq I] (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E))
    (k : ℕ) (x : E) (r : Fin (k + 1) → I) :
    iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r a)) =
      Real.exp (-t) * (Real.exp (-t) / ouSigma t) ^ k *
        ∫ z, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z) (b (r 0)) *
          hermiteProd (fun j ↦ (Finset.univ.filter fun a : Fin k ↦ r a.succ = j).card)
            (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E := by
  let r_rot : Fin (k + 1) → I := Fin.snoc (fun a : Fin k ↦ r a.succ) (r 0)
  have hrot_idx : tupleMultiIndex r_rot = tupleMultiIndex r := by
    rw [tupleMultiIndex_succ_last r_rot, tupleMultiIndex_succ_zero r]
    have hinit : (fun a : Fin k ↦ r_rot a.castSucc) = fun a : Fin k ↦ r a.succ := by
      ext a; simp [r_rot]
    have hlast : r_rot (Fin.last k) = r 0 := by simp [r_rot]
    rw [hinit, hlast]
  have hsymm : iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r a)) =
      iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r_rot a)) := by
    rw [iteratedFDeriv_stdGaussianMehler_eq_hermiteProd b ht hf_lp (k + 1) x r,
      iteratedFDeriv_stdGaussianMehler_eq_hermiteProd b ht hf_lp (k + 1) x r_rot]
    have hidx : (fun j ↦ (Finset.univ.filter fun a : Fin (k + 1) ↦ r a = j).card) =
        fun j ↦ (Finset.univ.filter fun a : Fin (k + 1) ↦ r_rot a = j).card := hrot_idx.symm
    rw [hidx]
  rw [hsymm, iteratedFDeriv_succ_apply_right]
  let v₀ : E := b (r 0)
  have hlast_b : b (r_rot (Fin.last k)) = v₀ := by simp [r_rot, v₀]
  have hinit_b : (Fin.init fun a : Fin (k + 1) ↦ b (r_rot a)) =
      fun a : Fin k ↦ b (r a.succ) := by ext a; simp [Fin.init, r_rot]
  rw [hlast_b, hinit_b]
  let evalCLM : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₀
  have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ (stdGaussianMehler t f)) x :=
    ((contDiff_stdGaussianMehler ht hf_lp).fderiv_right (by simp)).contDiffAt
  have hcomp := evalCLM.iteratedFDeriv_comp_left hcd_fderiv (i := k) (by simp)
  have heval_eq : ((iteratedFDeriv ℝ k (fderiv ℝ (stdGaussianMehler t f)) x)
      (fun a : Fin k ↦ b (r a.succ))) v₀ =
      iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (stdGaussianMehler t f) y v₀) x
        (fun a : Fin k ↦ b (r a.succ)) := by
    simpa [evalCLM, Function.comp_def] using
      (congrArg (fun M ↦ M (fun a : Fin k ↦ b (r a.succ))) hcomp).symm
  rw [heval_eq]
  let g₀ : E → ℝ := fun y ↦ fderiv ℝ f y v₀
  have hg₀_lp : MemLp g₀ 2 (stdGaussian E) :=
    memLp_fderiv_apply_unit hf hdf_lp (b.orthonormal.1 (r 0))
  have hfun_eq : (fun y ↦ fderiv ℝ (stdGaussianMehler t f) y v₀) =
      Real.exp (-t) • stdGaussianMehler t g₀ := by
    ext y
    simpa [Pi.smul_apply, smul_eq_mul, g₀] using
      fderiv_stdGaussianMehler_eq_of_memLp ht hf hf_lp hdf_lp y v₀
  rw [hfun_eq, iteratedFDeriv_const_smul_apply
    ((contDiff_stdGaussianMehler ht hg₀_lp).contDiffAt.of_le (by simp)), smul_apply, smul_eq_mul,
    iteratedFDeriv_stdGaussianMehler_eq_hermiteProd b ht hg₀_lp k x (fun a ↦ r a.succ),
    ← mul_assoc]

end SmoothnessAndIBP

/-! ### Pointwise and $L^2(\gamma)$ higher-derivative regularity bounds -/

section RegularityBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pointwise Hilbert--Schmidt higher-derivative bound**: for `t > 0`, `f ∈ C¹(E)` with
`f ∈ L²(stdGaussian E)` and `‖fderiv ℝ f ·‖ ∈ L²(stdGaussian E)`, any orthonormal basis
`b : OrthonormalBasis I ℝ E`, and `k : ℕ`,
`∑ r, (D^{k+1}(P_t f)(x)(b ∘ r)) ^ 2 ≤ k! * exp (-2 * t) * (exp (-2 * t) / (1 - exp (-2 * t))) ^ k
  * P_t (‖Df‖ ^ 2) x`. -/
theorem sum_iteratedFDeriv_stdGaussianMehler_sq_le {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E))
    (k : ℕ) (x : E) :
    ∑ r : Fin (k + 1) → I,
        (iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r a))) ^ 2 ≤
      (k.factorial : ℝ) * Real.exp (-2 * t) *
        (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
        stdGaussianMehler t (fun y ↦ ‖fderiv ℝ f y‖ ^ 2) x := by
  classical
  have hpref : (Real.exp (-t) * (Real.exp (-t) / ouSigma t) ^ k) ^ 2 =
      Real.exp (-2 * t) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, exp_neg_sq, ouSigma_sq_eq ht.le]
  have hsplit :
      ∑ r : Fin (k + 1) → I,
          (iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x (fun a ↦ b (r a))) ^ 2 =
        ∑ j : I, ∑ r' : Fin k → I,
          (iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x
            (fun a ↦ b (Fin.cons (α := fun _ ↦ I) j r' a))) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ I)).symm _ _ fun r ↦ by
      congr 2; ext a; simp
  rw [hsplit]
  have hgj_lp : ∀ j : I, MemLp (fun y ↦ fderiv ℝ f y (b j)) 2 (stdGaussian E) := fun j ↦
    memLp_fderiv_apply_unit hf hdf_lp (b.orthonormal.1 j)
  have hinner_le : ∀ j : I,
      ∑ r' : Fin k → I,
          (iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x
            (fun a ↦ b (Fin.cons (α := fun _ ↦ I) j r' a))) ^ 2 ≤
        (k.factorial : ℝ) * Real.exp (-2 * t) *
          (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
          stdGaussianMehler t (fun y ↦ (fderiv ℝ f y (b j)) ^ 2) x := by
    intro j
    have hterm : ∀ r' : Fin k → I,
        (iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x
          (fun a ↦ b (Fin.cons (α := fun _ ↦ I) j r' a))) ^ 2 =
          (Real.exp (-2 * t) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k) *
            (∫ z, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z) (b j) *
              hermiteProd (tupleMultiIndex r') (fun l ↦ ⟪b l, z⟫_ℝ) ∂stdGaussian E) ^ 2 := by
      intro r'
      rw [iteratedFDeriv_stdGaussianMehler_succ_eq_fderiv_hermiteProd b ht hf hf_lp hdf_lp k x
        (Fin.cons (α := fun _ ↦ I) j r'), mul_pow, hpref]
      congr 2
    simp_rw [hterm, ← Finset.mul_sum]
    have hnn : 0 ≤ Real.exp (-2 * t) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k := by
      rw [← hpref]; exact sq_nonneg _
    calc (Real.exp (-2 * t) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k) * _
        ≤ (Real.exp (-2 * t) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k) *
            ((k.factorial : ℝ) * stdGaussianMehler t (fun y ↦ (fderiv ℝ f y (b j)) ^ 2) x) :=
          mul_le_mul_of_nonneg_left (sum_sq_integral_mul_hermiteProd_le b ht (hgj_lp j) k x) hnn
      _ = (k.factorial : ℝ) * Real.exp (-2 * t) *
            (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
            stdGaussianMehler t (fun y ↦ (fderiv ℝ f y (b j)) ^ 2) x := by ring
  refine (Finset.sum_le_sum fun j _ ↦ hinner_le j).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  have hint_j : ∀ j : I,
      Integrable (fun z ↦ (fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z) (b j)) ^ 2)
        (stdGaussian E) := fun j ↦
    (memLp_two_iff_integrable_sq
      (memLp_comp_ouAffine_of_memLp ht x (hgj_lp j)).aestronglyMeasurable).1
      (memLp_comp_ouAffine_of_memLp ht x (hgj_lp j))
  simp only [stdGaussianMehler_def, ← ouSigma_def]
  rw [← integral_finset_sum_aux Finset.univ fun j _ ↦ hint_j j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  let w : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z))
  have hpt : ∀ j : I, fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z) (b j) = ⟪b j, w⟫_ℝ :=
    fun j ↦ by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := b j)
        (y := fderiv ℝ f (Real.exp (-t) • x + ouSigma t • z))).symm
  simp_rw [hpt]
  rw [b.sum_sq_inner_right w, (InnerProductSpace.toDual ℝ E).symm.norm_map _]

/-- **Pointwise operator-norm higher-derivative bound**: for `t > 0`, `f ∈ C¹(E)` with
`f ∈ L²(stdGaussian E)` and `‖fderiv ℝ f ·‖ ∈ L²(stdGaussian E)`, and `k : ℕ`,
`‖D^{k+1}(P_t f)(x)‖ ^ 2 ≤ k! * exp (-2 * t) * (exp (-2 * t) / (1 - exp (-2 * t))) ^ k
  * P_t (‖Df‖ ^ 2) x`. -/
theorem norm_iteratedFDeriv_stdGaussianMehler_sq_le {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E))
    (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖ ^ 2 ≤
      (k.factorial : ℝ) * Real.exp (-2 * t) *
        (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
        stdGaussianMehler t (fun y ↦ ‖fderiv ℝ f y‖ ^ 2) x :=
  (continuousMultilinearMap_opNorm_sq_le_sum_basis (stdOrthonormalBasis ℝ E) _).trans
    (sum_iteratedFDeriv_stdGaussianMehler_sq_le (stdOrthonormalBasis ℝ E) ht hf hf_lp hdf_lp k x)

/-- **Dimension-free $L^2(\gamma)$ higher-derivative regularity bound**: for `t > 0`, `f ∈ C¹(E)`
with `f ∈ L²(stdGaussian E)` and `‖fderiv ℝ f ·‖ ∈ L²(stdGaussian E)`, and `k : ℕ`,
`∫ x, ‖D^{k+1}(P_t f)(x)‖ ^ 2 ∂γ ≤ k! * exp (-2 * t) * (exp (-2 * t) / (1 - exp (-2 * t))) ^ k
  * ∫ y, ‖Df(y)‖ ^ 2 ∂γ`. -/
theorem integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E)) (k : ℕ) :
    ∫ x, ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖ ^ 2 ∂stdGaussian E ≤
      (k.factorial : ℝ) * Real.exp (-2 * t) *
        (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
        ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂stdGaussian E :=
  integral_sq_le_of_pointwise_mehler ht.le _
    ((((contDiff_stdGaussianMehler ht hf_lp).continuous_iteratedFDeriv (m := k + 1)
      (by simp)).norm).pow 2)
    (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq hdf_lp.aestronglyMeasurable).1 hdf_lp)
    (norm_iteratedFDeriv_stdGaussianMehler_sq_le ht hf hf_lp hdf_lp k)

/-- **`eLpNorm` form of the $L^2(\gamma)$ higher-derivative regularity bound**: for `t > 0`,
`f ∈ C¹(E)` with `f ∈ L²(stdGaussian E)` and `‖fderiv ℝ f ·‖ ∈ L²(stdGaussian E)`, and `k : ℕ`,
`eLpNorm (fun x ↦ ‖D^{k+1}(P_t f)(x)‖) 2 γ ≤
  ENNReal.ofReal (√k! * exp (-t) * (exp (-t) / ouSigma t) ^ k) * eLpNorm (‖Df ·‖) 2 γ`. -/
theorem eLpNorm_norm_iteratedFDeriv_stdGaussianMehler_le {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E)) (k : ℕ) :
    eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖) 2 (stdGaussian E) ≤
      ENNReal.ofReal (Real.sqrt (k.factorial : ℝ) * Real.exp (-t) *
        (Real.exp (-t) / ouSigma t) ^ k) *
        eLpNorm (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian E) := by
  have hσ : 0 < ouSigma t := ouSigma_pos ht
  set α : ℝ := Real.sqrt (k.factorial : ℝ) * Real.exp (-t) * (Real.exp (-t) / ouSigma t) ^ k
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_sq : α ^ 2 = (k.factorial : ℝ) * Real.exp (-2 * t) *
      (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k := by
    dsimp only [α]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul,
      div_pow, exp_neg_sq, ouSigma_sq_eq ht.le]
  have hdf_sq_int : Integrable (fun y ↦ ‖fderiv ℝ f y‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq hdf_lp.aestronglyMeasurable).1 hdf_lp
  have hlhs_cont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖) :=
    ((contDiff_stdGaussianMehler ht hf_lp).continuous_iteratedFDeriv (m := k + 1) (by simp)).norm
  have hlhs_memLp : MemLp (fun x ↦ ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖)
      2 (stdGaussian E) := by
    refine (memLp_two_iff_integrable_sq hlhs_cont.aestronglyMeasurable).2 ?_
    refine ((integrable_stdGaussianMehler ht.le hdf_sq_int).const_mul (α ^ 2)).mono'
      (hlhs_cont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hα_sq]
    exact norm_iteratedFDeriv_stdGaussianMehler_sq_le ht hf hf_lp hdf_lp k x
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [hlhs_memLp.eLpNorm_eq_integral_rpow_norm h2_ne0 h2_netop,
    hdf_lp.eLpNorm_eq_integral_rpow_norm h2_ne0 h2_netop, ← ENNReal.ofReal_mul hα_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have htoReal2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [htoReal2, Real.rpow_two, Real.norm_of_nonneg (norm_nonneg _), ← one_div,
    ← Real.sqrt_eq_rpow]
  have hint_le := integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le ht hf hf_lp hdf_lp k
  rw [← hα_sq] at hint_le
  calc Real.sqrt (∫ x, ‖iteratedFDeriv ℝ (k + 1) (stdGaussianMehler t f) x‖ ^ 2 ∂stdGaussian E)
      ≤ Real.sqrt (α ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂stdGaussian E) := Real.sqrt_le_sqrt hint_le
    _ = α * Real.sqrt (∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂stdGaussian E) := by
        rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_nn]

/-- **Zero-derivative $L^2(\gamma)$ smoothing bound**: for `t > 0`, any `g ∈ L²(stdGaussian E)`,
and `k : ℕ`,
`∫ x, ‖D^k(P_t g)(x)‖ ^ 2 ∂γ ≤ k! * (exp (-2 * t) / (1 - exp (-2 * t))) ^ k * ∫ y, g y ^ 2 ∂γ`. -/
theorem integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le_zero_deriv {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} (hg : MemLp g 2 (stdGaussian E)) (k : ℕ) :
    ∫ x, ‖iteratedFDeriv ℝ k (stdGaussianMehler t g) x‖ ^ 2 ∂stdGaussian E ≤
      (k.factorial : ℝ) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
        ∫ y, g y ^ 2 ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have hpref : ((Real.exp (-t) / ouSigma t) ^ k) ^ 2 =
      (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, exp_neg_sq, ouSigma_sq_eq ht.le]
  refine integral_sq_le_of_pointwise_mehler ht.le _
    ((((contDiff_stdGaussianMehler ht hg).continuous_iteratedFDeriv (m := k) (by simp)).norm).pow 2)
    (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg) fun x ↦ ?_
  refine (continuousMultilinearMap_opNorm_sq_le_sum_basis b _).trans ?_
  have hterm : ∀ r : Fin k → Fin (Module.finrank ℝ E),
      (iteratedFDeriv ℝ k (stdGaussianMehler t g) x (fun a ↦ b (r a))) ^ 2 =
        (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
          (∫ z, g (Real.exp (-t) • x + ouSigma t • z) *
            hermiteProd (tupleMultiIndex r) (fun j ↦ ⟪b j, z⟫_ℝ) ∂stdGaussian E) ^ 2 := fun r ↦ by
    rw [iteratedFDeriv_stdGaussianMehler_eq_hermiteProd b ht hg k x r, mul_pow, hpref]; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  have hnn : 0 ≤ (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k := by
    rw [← hpref]; exact sq_nonneg _
  calc (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k * _
      ≤ (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
          ((k.factorial : ℝ) * stdGaussianMehler t (fun y ↦ g y ^ 2) x) :=
        mul_le_mul_of_nonneg_left (sum_sq_integral_mul_hermiteProd_le b ht hg k x) hnn
    _ = (k.factorial : ℝ) * (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ k *
          stdGaussianMehler t (fun y ↦ g y ^ 2) x := by ring

end RegularityBounds

/-! ### Non-vacuity and boundary sharpness witnesses -/

section Witnesses

/-- Non-vacuity and exact attainment at `k = 0` on `ℝ` for `f = id`:
both sides of `integral_norm_iteratedFDeriv_stdGaussianMehler_sq_le` equal `exp (-2 * t)`. -/
example (t : ℝ) :
    ContDiff ℝ 1 (id : ℝ → ℝ) ∧ MemLp (id : ℝ → ℝ) 2 (stdGaussian ℝ) ∧
      MemLp (fun y : ℝ ↦ ‖fderiv ℝ (id : ℝ → ℝ) y‖) 2 (stdGaussian ℝ) ∧
      ∫ x, ‖iteratedFDeriv ℝ 1 (stdGaussianMehler t id) x‖ ^ 2 ∂stdGaussian ℝ =
        ((0 : ℕ).factorial : ℝ) * Real.exp (-2 * t) *
          (Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) ^ 0 *
          ∫ y, ‖fderiv ℝ (id : ℝ → ℝ) y‖ ^ 2 ∂stdGaussian ℝ := by
  refine ⟨contDiff_id,
    (memLp_one_add_norm_pow_stdGaussian (E := ℝ) 1).mono' continuous_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by rw [pow_one]; change ‖y‖ ≤ 1 + ‖y‖; linarith),
    by rw [show (fun y : ℝ ↦ ‖fderiv ℝ (id : ℝ → ℝ) y‖) = fun _ ↦ (1 : ℝ) by ext y; simp]
       exact memLp_const 1, ?_⟩
  have hmehler : stdGaussianMehler t id = fun x : ℝ ↦ Real.exp (-t) * x :=
    funext fun x ↦ by rw [stdGaussianMehler_real_eq_mehler, TauCeti.Probability.mehler_id]
  have hnorm1 : ∀ x : ℝ, ‖iteratedFDeriv ℝ 1 (stdGaussianMehler t id) x‖ = Real.exp (-t) :=
    fun x ↦ by
      have hfd : fderiv ℝ (fun y : ℝ ↦ Real.exp (-t) * y) x =
          Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ :=
        ((hasFDerivAt_id x).const_mul (Real.exp (-t))).fderiv
      rw [hmehler, norm_iteratedFDeriv_one, hfd, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_id, mul_one]
  simp_rw [hnorm1, exp_neg_sq, show ∀ y : ℝ, ‖fderiv ℝ (id : ℝ → ℝ) y‖ ^ 2 = 1 from fun _ ↦ by simp]
  simp

/-- Non-vacuity of `contDiff_stdGaussianMehler` on a non-differentiable `L²(stdGaussian ℝ)`
function (`x ↦ |x|`) and sharpness of `t > 0`: at `t = 0`, `stdGaussianMehler 0 (fun x ↦ |x|)` is
not smooth. -/
example {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (stdGaussianMehler t (fun x : ℝ ↦ |x|)) ∧
      ¬ ContDiff ℝ ∞ (stdGaussianMehler 0 (fun x : ℝ ↦ |x|)) := by
  have habs_lp : MemLp (fun x : ℝ ↦ |x|) 2 (stdGaussian ℝ) :=
    (memLp_one_add_norm_pow_stdGaussian (E := ℝ) 1).mono' continuous_abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [pow_one, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]; linarith)
  refine ⟨contDiff_stdGaussianMehler ht habs_lp, fun hcd ↦ ?_⟩
  rw [show stdGaussianMehler 0 (fun x : ℝ ↦ |x|) = fun x : ℝ ↦ |x| from
    funext fun x ↦ stdGaussianMehler_zero _ x] at hcd
  have hd : HasDerivAt (fun x : ℝ ↦ |x|) (deriv (fun x : ℝ ↦ |x|) 0) 0 :=
    (hcd.differentiable (by simp) 0).hasDerivAt
  have h1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
    exact ((hasDerivWithinAt_id 0 (Set.Ici 0)).congr (fun y hy ↦ abs_of_nonneg hy)
      (by simp)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
    exact ((hasDerivWithinAt_id 0 (Set.Iic 0)).neg.congr (fun y hy ↦ abs_of_nonpos hy)
      (by simp)).derivWithin (uniqueDiffWithinAt_Iic 0)
  linarith

end Witnesses

end PaperLib.ProbabilityTheory
