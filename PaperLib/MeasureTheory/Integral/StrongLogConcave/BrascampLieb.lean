/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Brascamp–Lieb Poincaré Inequality for Strongly Log-Concave Measures

This module proves the functional Brascamp–Lieb Poincaré variance inequality
$\mathrm{Var}_\mu(f) \le \kappa^{-1} \int_E \|\nabla f(x)\|^2\,\mathrm{d}\mu(x)$
for every $\kappa$-strongly log-concave probability measure $\mathrm{d}\mu = Z^{-1} e^{-V(x)}\,dx$
($\kappa > 0$) on a finite-dimensional real inner product space $E$ and every everywhere
differentiable observable $f \colon E \to \mathbb{R}$ with $f, \|\nabla f\| \in L^2(\mu)$.

The proof proceeds in three stages:
1. For $C^2$ strongly convex potentials $V$ and $C^2_c$ observables $g$, lower-bound the Hessian
   of $V$ by $\kappa I$ and bound the carré du champ $\langle (\nabla^2 V)^{-1} \nabla g, \nabla g
   \rangle \le \kappa^{-1} \|\nabla g\|^2$ in the Hessian Brascamp–Lieb inequality.
2. Remove the $C^2$ regularity hypothesis on $V$ by convolving $V$ with a shrinking family of
   symmetric smooth bump functions, which preserves $\kappa$-strong convexity and dominates $V$
   pointwise by midpoint strong convexity.
3. Extend from $C^2_c$ observables to arbitrary everywhere-differentiable observables
   $f, \|\nabla f\| \in L^2(\mu)$ via local mollification (commuting $\nabla$ with convolution on
   an open set via orthogonal line disintegration and the fundamental theorem of calculus),
   weighted $L^2$ convergence, and smooth radial cutoffs.

From the main theorem we deduce the Gaussian-weighted convex-potential Brascamp–Lieb inequality for
$\mathrm{d}\mu = e^{-V}\,\mathrm{d}\gamma_E$ with $V$ convex, identify the standard Gaussian
$\gamma_E$ with `logConcaveMeasure (fun x ↦ (1 / 2) * ‖x‖ ^ 2)`, and record a one-dimensional
sharpness witness showing equality on `id`.

## Main declarations

* `MeasureTheory.StrongConvexOn.integral_logConcaveMeasure_eq`:
  expresses `∫ u ∂(logConcaveMeasure V)` as `(logConcavePartition V)⁻¹ * ∫ exp (-V x) * u x`.
* `MeasureTheory.gradient_convolution_eq_of_differentiable`:
  commutes `gradient` with convolution by a `C¹_c` kernel on an open set `U`.
* `MeasureTheory.tendsto_integral_mul_norm_sq_of_tendsto_eLpNorm_two`:
  weighted $L^2$-norm convergence under bounded nonnegative weights.
* `MeasureTheory.variance_le_integral_norm_gradient_sq_of_hasCompactSupport`:
  smooth radial cutoff extension of a Poincaré inequality from compactly supported differentiable
  observables to all differentiable observables in $L^2(\mu)$.
* `MeasureTheory.StrongConvexOn.variance_le_inv_mul_integral_norm_gradient_sq`:
  Brascamp–Lieb Poincaré inequality for `logConcaveMeasure V` with `StrongConvexOn Set.univ κ V`
  (`0 < κ`) and `Differentiable ℝ f`.
* `MeasureTheory.stdGaussian_eq_logConcaveMeasure_half_norm_sq`:
  identifies `ProbabilityTheory.stdGaussian E` with
  `logConcaveMeasure (fun x ↦ (1 / 2) * ‖x‖ ^ 2)`.
* `MeasureTheory.variance_le_integral_norm_gradient_sq_withDensity_stdGaussian`:
  Brascamp–Lieb Poincaré inequality for `(stdGaussian E).withDensity (fun x ↦ ofReal (exp (-V x)))`
  with `ConvexOn ℝ Set.univ V`.
* `MeasureTheory.variance_id_eq_integral_norm_gradient_sq_stdGaussian_real`:
  equality witness showing `stdGaussian ℝ` saturates the inequality on `id`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Smooth Strongly Convex Brascamp–Lieb Inequality for $C^2_c$ Observables -/

section SmoothC2c

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma inner_potentialHessian_ge_of_strongConvexOn {κ : ℝ} {V : E → ℝ}
    (hV_c2 : ContDiff ℝ 2 V) (hV : StrongConvexOn Set.univ κ V) (y v : E) :
    κ * ‖v‖ ^ 2 ≤ ⟪potentialHessian V y v, v⟫ := by
  let φ : E → ℝ := fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
  have hφ_c2 : ContDiff ℝ 2 φ := hV_c2.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hφ_grad : ∀ z : E, gradient φ z = gradient V z - κ • z := fun z ↦ by
    have hq : DifferentiableAt ℝ (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) z :=
      (contDiff_const.mul (contDiff_norm_sq ℝ) : ContDiff ℝ 2 _).differentiable two_ne_zero z
    rw [show φ = V - fun x : E ↦ (κ / 2) * ‖x‖ ^ 2 from rfl,
      TauCeti.gradient_sub (hV_c2.differentiable two_ne_zero z) hq]
    simpa using TauCeti.gradient_mul_norm_sq_add κ 0 z
  have hφ_hess : potentialHessian φ y v = potentialHessian V y v - κ • v := by
    have hVd : DifferentiableAt ℝ (gradient V) y :=
      (hV_c2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero y
    have hfd : HasFDerivAt (fun z : E ↦ gradient V z - κ • z)
        (fderiv ℝ (gradient V) y - κ • ContinuousLinearMap.id ℝ E) y :=
      hVd.hasFDerivAt.sub ((hasFDerivAt_id y).const_smul κ)
    rw [potentialHessian_apply, funext hφ_grad, hfd.fderiv]
    simp [potentialHessian_apply]
  let r : ℝ → ℝ := fun t ↦ φ (y + t • v)
  let r' : ℝ → ℝ := fun t ↦ ⟪gradient φ (y + t • v), v⟫
  let r'' : ℝ → ℝ := fun t ↦ ⟪potentialHessian φ (y + t • v) v, v⟫
  have hr_conv : ConvexOn ℝ Set.univ r := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have haff : y + (a • s + b • t) • v = a • (y + s • v) + b • (y + t • v) := by
      have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
      simp only [smul_eq_mul, add_smul, smul_add, smul_smul]
      calc y + ((a * s) • v + (b * t) • v)
          = (a • y + b • y) + ((a * s) • v + (b * t) • v) := by rw [hy]
        _ = a • y + (a * s) • v + (b • y + (b * t) • v) := by abel
    simpa only [r, haff] using hφ_conv.2 (mem_univ (y + s • v)) (mem_univ (y + t • v)) ha hb hab
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hc := ((hφ_c2.differentiable two_ne_zero _).hasGradientAt.hasFDerivAt).comp_hasDerivAt
      t hray
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hr'_deriv : ∀ t : ℝ, HasDerivAt r' (r'' t) t := fun t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hgd : DifferentiableAt ℝ (gradient φ) (y + t • v) :=
      (hφ_c2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero _
    have hi := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      (hgd.hasFDerivAt.comp_hasDerivAt t hray))
    simpa only [r', r'', Function.comp_def, innerSL_apply_apply, potentialHessian_apply,
      real_inner_comm v] using hi
  have hr'_mono : Monotone r' := by
    have hm := hr_conv.monotoneOn_deriv (fun t _ ↦ (hr_deriv t).differentiableAt)
    intro s t hst
    have h1 := hm (mem_univ s) (mem_univ t) hst
    rwa [(hr_deriv s).deriv, (hr_deriv t).deriv] at h1
  have hr''_nn : 0 ≤ r'' 0 := by rw [← (hr'_deriv 0).deriv]; exact hr'_mono.deriv_nonneg
  have h0 : 0 ≤ ⟪potentialHessian φ y v, v⟫ := by simpa [r''] using hr''_nn
  rw [hφ_hess, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq] at h0
  linarith

private lemma potentialCarreDuChamp_le_inv_mul_norm_gradient_sq {κ : ℝ} {ψ : E → ℝ} (hκ : 0 < κ)
    (hhess : ∀ y v : E, κ * ‖v‖ ^ 2 ≤ ⟪potentialHessian ψ y v, v⟫) (g : E → ℝ) (y : E) :
    potentialCarreDuChamp ψ g g y ≤ κ⁻¹ * ‖gradient g y‖ ^ 2 := by
  have hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫ := fun v hv ↦
    lt_of_lt_of_le (mul_pos hκ (pow_pos (norm_pos_iff.mpr hv) 2)) (hhess y v)
  have hinj := injective_potentialHessian_of_pos hpd
  set u := gradient g y
  set w := potentialHessianInv ψ y u
  have hHw : potentialHessian ψ y w = u :=
    LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) u
  have hnorm_w : ‖w‖ ≤ κ⁻¹ * ‖u‖ := by
    by_cases hw : w = 0
    · rw [hw, norm_zero]; positivity
    · have h1 : κ * ‖w‖ ^ 2 ≤ ‖u‖ * ‖w‖ :=
        (hhess y w).trans ((hHw ▸ real_inner_le_norm u w))
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h2 : κ * ‖w‖ ≤ ‖u‖ := by nlinarith [sq ‖w‖]
      calc ‖w‖ = κ⁻¹ * (κ * ‖w‖) := by field_simp [hκ.ne']
        _ ≤ κ⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ.le)
  rw [potentialCarreDuChamp_def]
  calc ⟪w, u⟫ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
    _ ≤ (κ⁻¹ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg u)
    _ = κ⁻¹ * ‖u‖ ^ 2 := by ring

private lemma exists_bounds_of_contDiff_two_hasCompactSupport {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    ∃ Mg Gg : ℝ, 0 ≤ Mg ∧ 0 ≤ Gg ∧ (∀ x, |g x| ≤ Mg) ∧
      Continuous (fun x : E ↦ ‖gradient g x‖ ^ 2) ∧
      ∀ x, |‖gradient g x‖ ^ 2| ≤ Gg := by
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hg.continuous
  have hgrad_cont : Continuous (fun x : E ↦ ‖gradient g x‖ ^ 2) :=
    ((hg.gradient_right (m := 1) (by norm_num)).continuous.norm).pow 2
  have hgrad_supp : HasCompactSupport (fun x : E ↦ ‖gradient g x‖ ^ 2) :=
    hsupp.gradient.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp)
  obtain ⟨G₀, hG₀⟩ := hgrad_supp.exists_bound_of_continuous hgrad_cont
  exact ⟨max M₀ 0, max G₀ 0, le_max_right _ _, le_max_right _ _,
    fun x ↦ (Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left _ _),
    hgrad_cont, fun x ↦ (Real.norm_eq_abs _ ▸ hG₀ x).trans (le_max_left _ _)⟩

variable [MeasurableSpace E] [BorelSpace E]

private lemma potentialMeasure_add_log_partition_eq {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    potentialMeasure (fun x ↦ V x + Real.log (logConcavePartition V)) = logConcaveMeasure V := by
  have hZ : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ
  rw [potentialMeasure_def, logConcaveMeasure_def]
  congr 1 with x; congr 1
  rw [logConcaveDensity_apply, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log hZ, mul_comm]

private lemma variance_le_inv_mul_integral_norm_gradient_sq_of_c2_potential
    {κ : ℝ} {V g : E → ℝ} (hκ : 0 < κ) (hV_c2 : ContDiff ℝ 2 V)
    (hV : StrongConvexOn Set.univ κ V) (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    variance g (logConcaveMeasure V) ≤
      κ⁻¹ * ∫ x, ‖gradient g x‖ ^ 2 ∂(logConcaveMeasure V) := by
  set ψ : E → ℝ := fun x ↦ V x + Real.log (logConcavePartition V)
  have hψ_c2 : ContDiff ℝ 2 ψ := hV_c2.add contDiff_const
  have hψ_sc : StrongConvexOn Set.univ κ ψ := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hV ⊢
    have heq : (fun x ↦ ψ x - (κ / 2) * ‖x‖ ^ 2) =
        fun x ↦ (V x - (κ / 2) * ‖x‖ ^ 2) + Real.log (logConcavePartition V) := by
      ext x; dsimp only [ψ]; ring
    rw [heq]; exact hV.add (convexOn_const _ convex_univ)
  have hhess := inner_potentialHessian_ge_of_strongConvexOn hψ_c2 hψ_sc
  have hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫ := fun y v hv ↦
    lt_of_lt_of_le (mul_pos hκ (pow_pos (norm_pos_iff.mpr hv) 2)) (hhess y v)
  have hmeas := potentialMeasure_add_log_partition_eq hκ hV
  have hprob : IsProbabilityMeasure (potentialMeasure ψ) := by
    rw [hmeas]; exact hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hbl := variance_le_integral_potentialCarreDuChamp_of_hasCompactSupport
    hψ_c2 hpd hprob hg hsupp
  rw [hmeas] at hbl
  obtain ⟨_, Gg, _, _, _, hgrad_cont, hgrad_bdd⟩ :=
    exists_bounds_of_contDiff_two_hasCompactSupport hg hsupp
  have : IsProbabilityMeasure (logConcaveMeasure V) := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hrhs_int : Integrable (fun x : E ↦ κ⁻¹ * ‖gradient g x‖ ^ 2) (logConcaveMeasure V) :=
    (Integrable.of_bound hgrad_cont.aestronglyMeasurable Gg (ae_of_all _ hgrad_bdd)).const_mul κ⁻¹
  calc variance g (logConcaveMeasure V)
      ≤ ∫ y, potentialCarreDuChamp ψ g g y ∂(logConcaveMeasure V) := hbl
    _ ≤ ∫ y, κ⁻¹ * ‖gradient g y‖ ^ 2 ∂(logConcaveMeasure V) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun y ↦ potentialCarreDuChamp_self_nonneg hψ_c2 (hpd y) g) hrhs_int
          (ae_of_all _ fun y ↦ potentialCarreDuChamp_le_inv_mul_norm_gradient_sq hκ hhess g y)
    _ = κ⁻¹ * ∫ y, ‖gradient g y‖ ^ 2 ∂(logConcaveMeasure V) := integral_const_mul _ _

end SmoothC2c

/-! ### 2. Removing $C^2$ Regularity of $V$ via Symmetric Bump Mollification -/

section NonSmoothPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Variance convergence under a sequence of probability measures when first and second moments of a
bounded observable converge. -/
private lemma tendsto_variance_of_tendsto_integral
    {μn : ℕ → Measure E} {μ : Measure E} [∀ n, IsProbabilityMeasure (μn n)]
    [IsProbabilityMeasure μ] {g : E → ℝ} {Mg : ℝ}
    (hg_m : Measurable g) (hg_bdd : ∀ x, |g x| ≤ Mg)
    (hm1 : Tendsto (fun n ↦ ∫ x, g x ∂(μn n)) atTop (𝓝 (∫ x, g x ∂μ)))
    (hm2 : Tendsto (fun n ↦ ∫ x, (g x) ^ 2 ∂(μn n)) atTop (𝓝 (∫ x, (g x) ^ 2 ∂μ))) :
    Tendsto (fun n ↦ variance g (μn n)) atTop (𝓝 (variance g μ)) := by
  have hmem : ∀ n, MemLp g 2 (μn n) := fun n ↦
    MemLp.of_bound hg_m.aestronglyMeasurable Mg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hmem0 : MemLp g 2 μ :=
    MemLp.of_bound hg_m.aestronglyMeasurable Mg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have heq : (fun n ↦ variance g (μn n)) =
      fun n ↦ (∫ x, (g x) ^ 2 ∂(μn n)) - (∫ x, g x ∂(μn n)) ^ 2 :=
    funext fun n ↦ variance_eq_sub (hmem n)
  rw [heq, variance_eq_sub hmem0]
  exact hm2.sub (hm1.pow 2)

variable [BorelSpace E]

private lemma strongConvexOn_normed_convolution {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn Set.univ κ V) (ρ : ContDiffBump (0 : E)) :
    StrongConvexOn Set.univ κ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] V) := by
  have hV_cont : Continuous V := hV.continuous_of_univ
  have hint : ∀ x : E, Integrable (fun t : E ↦ ρ.normed volume t * V (x - t)) volume := fun x ↦
    (ρ.continuous_normed.mul
      (hV_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ρ.hasCompactSupport_normed.mul_right
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  have hcomb : ∀ t : E, ρ.normed volume t * V (a • x + b • y - t) ≤
      a * (ρ.normed volume t * V (x - t)) + b * (ρ.normed volume t * V (y - t)) -
        a * b * (κ / 2 * ‖x - y‖ ^ 2) * ρ.normed volume t := fun t ↦ by
    have hsub : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      have ht : a • t + b • t = t := by rw [← add_smul, hab, one_smul]
      simp only [smul_sub]
      calc a • x + b • y - t = a • x + b • y - (a • t + b • t) := by rw [ht]
        _ = (a • x - a • t) + (b • y - b • t) := by abel
    have hsc := hV.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    rw [← hsub, show (x - t) - (y - t) = x - y by abel] at hsc
    simp only [smul_eq_mul] at hsc
    have hmul := mul_le_mul_of_nonneg_left hsc (ρ.nonneg_normed (μ := volume) t)
    calc ρ.normed volume t * V (a • x + b • y - t)
        ≤ ρ.normed volume t * (a * V (x - t) + b * V (y - t) -
            a * b * (κ / 2 * ‖x - y‖ ^ 2)) := hmul
      _ = a * (ρ.normed volume t * V (x - t)) + b * (ρ.normed volume t * V (y - t)) -
            a * b * (κ / 2 * ‖x - y‖ ^ 2) * ρ.normed volume t := by ring
  have h1 : Integrable (fun t : E ↦ a * (ρ.normed volume t * V (x - t)) +
      b * (ρ.normed volume t * V (y - t))) volume :=
    ((hint x).const_mul a).add ((hint y).const_mul b)
  have h2 : Integrable (fun t : E ↦ a * b * (κ / 2 * ‖x - y‖ ^ 2) * ρ.normed volume t) volume :=
    ρ.integrable_normed.const_mul _
  have hmono := integral_mono (hint (a • x + b • y)) (h1.sub h2) hcomb
  have hrhs_eq : ∫ t : E, (a * (ρ.normed volume t * V (x - t)) +
      b * (ρ.normed volume t * V (y - t)) -
      a * b * (κ / 2 * ‖x - y‖ ^ 2) * ρ.normed volume t) =
      a * (∫ t, ρ.normed volume t * V (x - t)) + b * (∫ t, ρ.normed volume t * V (y - t)) -
        a * b * (κ / 2 * ‖x - y‖ ^ 2) := by
    rw [integral_sub h1 h2, integral_add ((hint x).const_mul a) ((hint y).const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, ρ.integral_normed, mul_one]
  exact hmono.trans_eq hrhs_eq

private lemma le_normed_convolution_of_strongConvexOn {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ρ : ContDiffBump (0 : E)) (x : E) :
    V x ≤ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] V) x := by
  have hV_cont : Continuous V := hV.continuous_of_univ
  have hint_sub : Integrable (fun t : E ↦ ρ.normed volume t * V (x - t)) volume :=
    (ρ.continuous_normed.mul
      (hV_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ρ.hasCompactSupport_normed.mul_right
  have hint_add : Integrable (fun t : E ↦ ρ.normed volume t * V (x + t)) volume :=
    (ρ.continuous_normed.mul
      (hV_cont.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        ρ.hasCompactSupport_normed.mul_right
  have hsymm : ∫ t : E, ρ.normed volume t * V (x - t) =
      ∫ t : E, ρ.normed volume t * V (x + t) := by
    rw [← integral_neg_eq_self (fun t : E ↦ ρ.normed volume t * V (x - t)) volume]
    congr 1 with t; rw [ρ.normed_neg, sub_neg_eq_add]
  have havg : (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] V) x =
      ∫ t : E, ρ.normed volume t * ((V (x - t) + V (x + t)) / 2) := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    have h1 : ∫ t : E, ρ.normed volume t * ((V (x - t) + V (x + t)) / 2) =
        (∫ t : E, (ρ.normed volume t * V (x - t) + ρ.normed volume t * V (x + t))) / 2 := by
      rw [← integral_div]; congr 1 with t; ring
    rw [h1, integral_add hint_sub hint_add, ← hsymm]; ring
  rw [havg, show V x = ∫ t : E, ρ.normed volume t * V x by
    rw [integral_mul_const, ρ.integral_normed, one_mul]]
  have hi_avg : Integrable
      (fun t : E ↦ ρ.normed volume t * ((V (x - t) + V (x + t)) / 2)) volume :=
    ((hint_sub.add hint_add).div_const 2).congr
      (ae_of_all _ fun t ↦ by simp only [Pi.add_apply]; ring)
  refine integral_mono (ρ.integrable_normed.mul_const (V x)) hi_avg fun t ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
  have hmid := hV.midpoint_le (x - t) (x + t)
  rw [show (2 : ℝ)⁻¹ • ((x - t) + (x + t)) = x by
    rw [show (x - t) + (x + t) = (2 : ℝ) • x by module, smul_smul]; norm_num] at hmid
  linarith [show 0 ≤ κ / 8 * ‖(x - t) - (x + t)‖ ^ 2 by positivity]

/-- Integration against a strongly log-concave measure `logConcaveMeasure V` expands as
`(logConcavePartition V)⁻¹ * ∫ x, Real.exp (-V x) * u x ∂volume`. -/
theorem StrongConvexOn.integral_logConcaveMeasure_eq {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (u : E → ℝ) :
    ∫ x, u x ∂(logConcaveMeasure V) =
      (logConcavePartition V)⁻¹ * ∫ x, Real.exp (-V x) * u x := by
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (logConcaveDensity V x)) :=
    hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
  rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ _).le, logConcaveDensity_apply,
    smul_eq_mul, mul_assoc, integral_const_mul]

private lemma variance_le_inv_mul_integral_norm_gradient_sq_of_c2c
    {κ : ℝ} {V g : E → ℝ} (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V)
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    variance g (logConcaveMeasure V) ≤
      κ⁻¹ * ∫ x, ‖gradient g x‖ ^ 2 ∂(logConcaveMeasure V) := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let Vn : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] V
  have hVn_c2 : ∀ n, ContDiff ℝ 2 (Vn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((ρ n).contDiff_normed (n := 2)) hV.continuous_of_univ.locallyIntegrable
  have hVn_sc : ∀ n, StrongConvexOn Set.univ κ (Vn n) := fun n ↦
    strongConvexOn_normed_convolution hV (ρ n)
  have hVn_ge : ∀ n x, V x ≤ Vn n x := fun n x ↦
    le_normed_convolution_of_strongConvexOn hκ hV (ρ n) x
  have hVn_lim : ∀ x, Tendsto (fun n ↦ Vn n x) atTop (𝓝 (V x)) := fun x ↦
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hV.continuous_of_univ x
  have hlim_mul : ∀ {u : E → ℝ} {M : ℝ}, Continuous u → (∀ x, |u x| ≤ M) →
      Tendsto (fun n ↦ ∫ x, Real.exp (-Vn n x) * u x) atTop
        (𝓝 (∫ x, Real.exp (-V x) * u x)) := fun {u M} hu hM ↦
    tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (-V x) * M)
      (fun n ↦ ((Real.continuous_exp.comp (hVn_c2 n).continuous.neg).mul hu).aestronglyMeasurable)
      ((hV.integrable_exp_neg hκ).mul_const M)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hVn_ge n x)))
          (hM x) (abs_nonneg _) (Real.exp_nonneg _))
      (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _ |>.comp (hVn_lim x).neg).mul_const (u x))
  have hZ_lim : Tendsto (fun n ↦ logConcavePartition (Vn n)) atTop (𝓝 (logConcavePartition V)) := by
    simpa only [logConcavePartition_def, mul_one] using
      hlim_mul (u := fun _ ↦ (1 : ℝ)) (M := 1) continuous_const (fun _ ↦ by norm_num)
  have hlim_meas : ∀ {u : E → ℝ} {M : ℝ}, Continuous u → (∀ x, |u x| ≤ M) →
      Tendsto (fun n ↦ ∫ x, u x ∂(logConcaveMeasure (Vn n))) atTop
        (𝓝 (∫ x, u x ∂(logConcaveMeasure V))) := fun hu hM ↦ by
    simp_rw [(hVn_sc _).integral_logConcaveMeasure_eq hκ, hV.integral_logConcaveMeasure_eq hκ]
    exact (hZ_lim.inv₀ (hV.logConcavePartition_pos hκ).ne').mul (hlim_mul hu hM)
  obtain ⟨Mg, Gg, _, _, hg_bdd, hgrad_cont, hgrad_bdd⟩ :=
    exists_bounds_of_contDiff_two_hasCompactSupport hg hsupp
  have : IsProbabilityMeasure (logConcaveMeasure V) := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have : ∀ n, IsProbabilityMeasure (logConcaveMeasure (Vn n)) := fun n ↦
    (hVn_sc n).isProbabilityMeasure_logConcaveMeasure hκ
  have hvar_lim := tendsto_variance_of_tendsto_integral hg.continuous.measurable hg_bdd
    (hlim_meas hg.continuous hg_bdd)
    (hlim_meas (u := fun x ↦ (g x) ^ 2) (M := Mg ^ 2) (hg.continuous.pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2)
  exact le_of_tendsto_of_tendsto hvar_lim ((hlim_meas hgrad_cont hgrad_bdd).const_mul κ⁻¹)
    (Eventually.of_forall fun n ↦
      variance_le_inv_mul_integral_norm_gradient_sq_of_c2_potential
        hκ (hVn_c2 n) (hVn_sc n) hg hsupp)

end NonSmoothPotential

/-! ### 3. Local Mollifier Gradient Identity, $L^2$ Convergence, and Radial Cutoffs -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Dominated convergence of variances under a fixed probability measure `μ`. -/
private lemma tendsto_variance_of_bound {μ : Measure E} [IsProbabilityMeasure μ]
    {gn : ℕ → E → ℝ} {h : E → ℝ} {M : ℝ}
    (hgn_m : ∀ n, AEStronglyMeasurable (gn n) μ) (hh2 : MemLp h 2 μ)
    (hbdd : ∀ n x, ‖gn n x‖ ≤ M) (hpt : ∀ x, Tendsto (fun n ↦ gn n x) atTop (𝓝 (h x))) :
    Tendsto (fun n ↦ variance (gn n) μ) atTop (𝓝 (variance h μ)) := by
  have h1 := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hgn_m (integrable_const M)
    (fun n ↦ ae_of_all _ (hbdd n)) (ae_of_all _ hpt)
  have h2 : Tendsto (fun n ↦ ∫ x, (gn n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (h x) ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun n ↦ (hgn_m n).pow 2) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbdd n x) 2)
      (ae_of_all _ fun x ↦ (hpt x).pow 2)
  have hmem : ∀ n, MemLp (gn n) 2 μ := fun n ↦ MemLp.of_bound (hgn_m n) M (ae_of_all _ (hbdd n))
  have heq : (fun n ↦ variance (gn n) μ) = fun n ↦ (∫ x, (gn n x) ^ 2 ∂μ) - (∫ x, gn n x ∂μ) ^ 2 :=
    funext fun n ↦ variance_eq_sub (hmem n)
  rw [heq, variance_eq_sub hh2]
  exact h2.sub (h1.pow 2)

variable [BorelSpace E]

/-- For an everywhere differentiable function `h : E → ℝ` whose gradient is integrable on an open
set `U`, convolving with a `C¹_c` kernel `ρ` commutes with taking the gradient at every point `x`
whose translated support `x - tsupport ρ` lies inside `U`. -/
theorem gradient_convolution_eq_of_differentiable
    {h ρ : E → ℝ} {U : Set E} (hh : Differentiable ℝ h) (hU : IsOpen U)
    (hgrad_int : IntegrableOn (gradient h) U volume)
    (hρ_c1 : ContDiff ℝ 1 ρ) (hρ_supp : HasCompactSupport ρ)
    {x : E} (hxU : ∀ y ∈ tsupport ρ, x - y ∈ U) :
    gradient (ρ ⋆[lsmul ℝ ℝ, volume] h) x =
      (ρ ⋆[lsmul ℝ ℝ, volume] U.indicator (gradient h)) x := by
  apply ext_inner_right ℝ
  intro v
  by_cases hv : v = 0
  · simp [hv]
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hv_eq : v = ‖v‖ • e := by
    simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
  suffices hunit : ⟪gradient (ρ ⋆[lsmul ℝ ℝ, volume] h) x, e⟫ =
      ⟪(ρ ⋆[lsmul ℝ ℝ, volume] U.indicator (gradient h)) x, e⟫ by
    calc ⟪gradient (ρ ⋆[lsmul ℝ ℝ, volume] h) x, v⟫
        = ‖v‖ * ⟪gradient (ρ ⋆[lsmul ℝ ℝ, volume] h) x, e⟫ := by
            conv_lhs => rw [hv_eq]; rw [inner_smul_right]
      _ = ‖v‖ * ⟪(ρ ⋆[lsmul ℝ ℝ, volume] U.indicator (gradient h)) x, e⟫ := by rw [hunit]
      _ = ⟪(ρ ⋆[lsmul ℝ ℝ, volume] U.indicator (gradient h)) x, v⟫ := by
            conv_rhs => rw [hv_eq]; rw [inner_smul_right]
  have hlhs_fd := hρ_supp.hasFDerivAt_convolution_left (L := lsmul ℝ ℝ) (μ := volume)
    hρ_c1 hh.continuous.locallyIntegrable x
  have hlhs : ⟪gradient (ρ ⋆[lsmul ℝ ℝ, volume] h) x, e⟫ =
      ∫ z : E, fderiv ℝ ρ (x - z) e * h z := by
    rw [inner_gradient_left, hlhs_fd.fderiv]
    have heval : ((fderiv ℝ ρ ⋆[(lsmul ℝ ℝ).precompL E, volume] h) x) e =
        ∫ t : E, fderiv ℝ ρ t e * h (x - t) := by
      simp only [convolution_def]
      have hcomm := (ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm (μ := volume)
        (φ := fun t : E ↦ ((lsmul ℝ ℝ).precompL E (fderiv ℝ ρ t)) (h (x - t))) ?_
      · simpa only [ContinuousLinearMap.apply_apply, precompL_apply, lsmul_apply,
          smul_eq_mul] using hcomm.symm
      · have hcont : Continuous (fun t : E ↦
            ((lsmul ℝ ℝ).precompL E (fderiv ℝ ρ t)) (h (x - t))) :=
          (((lsmul ℝ ℝ).precompL E).continuous.comp
            (hρ_c1.continuous_fderiv one_ne_zero)).clm_apply
              (hh.continuous.comp (continuous_const.sub continuous_id))
        refine hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hρ_supp.fderiv ℝ).isCompact fun t ht ↦
            subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
              Function.mem_support.mp ht (by simp [h0])))
    rw [heval, ← integral_sub_left_eq_self (fun t : E ↦ fderiv ℝ ρ t e * h (x - t)) volume x]
    congr 1 with z; rw [sub_sub_cancel]
  have hu_int : Integrable (U.indicator (gradient h)) volume :=
    (integrable_indicator_iff hU.measurableSet).mpr hgrad_int
  obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_c1.continuous
  have hrhs_int : Integrable (fun t : E ↦ ρ t • U.indicator (gradient h) (x - t)) volume := by
    have hshift := hu_int.comp_sub_left x
    refine (hshift.norm.const_mul (max Mρ 0)).mono'
      (hρ_c1.continuous.aestronglyMeasurable.smul hshift.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hMρ t).trans (le_max_left _ _)) (norm_nonneg _))
  have hrhs : ⟪(ρ ⋆[lsmul ℝ ℝ, volume] U.indicator (gradient h)) x, e⟫ =
      ∫ z : E, ρ (x - z) * ⟪U.indicator (gradient h) z, e⟫ := by
    simp only [convolution_def, lsmul_apply]
    have hcomm := (innerSL ℝ e).integral_comp_comm hrhs_int
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm, ← hcomm,
      ← integral_sub_left_eq_self
        (fun t : E ↦ ⟪e, ρ t • U.indicator (gradient h) (x - t)⟫) volume x]
    congr 1 with z; rw [sub_sub_cancel, inner_smul_right, real_inner_comm]
  rw [hlhs, hrhs]
  have h1_int : Integrable (fun z : E ↦ fderiv ℝ ρ (x - z) e * h z) volume := by
    have hcont : Continuous (fun z : E ↦ fderiv ℝ ρ (x - z) e * h z) :=
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hρ_c1.continuous_fderiv one_ne_zero)).comp
          (continuous_const.sub continuous_id)).mul hh.continuous
    have hcs : HasCompactSupport (fun z : E ↦ fderiv ℝ ρ (x - z) e) :=
      ((hρ_supp.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L e) (by simp)).comp_homeomorph
        (Homeomorph.subLeft x)
    exact hcont.integrable_of_hasCompactSupport hcs.mul_right
  have h2_int : Integrable (fun z : E ↦ ρ (x - z) * ⟪U.indicator (gradient h) z, e⟫) volume := by
    have hshift : Integrable (fun z : E ↦ ⟪U.indicator (gradient h) z, e⟫) volume := by
      simpa only [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ e).integrable_comp hu_int
    refine (hshift.norm.const_mul (max Mρ 0)).mono'
      ((hρ_c1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hshift.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _ ▸ hMρ (x - z)).trans (le_max_left _ _)) (abs_nonneg _))
  set Φ : E → ℝ := fun z ↦
    fderiv ℝ ρ (x - z) e * h z - ρ (x - z) * ⟪U.indicator (gradient h) z, e⟫
  suffices hzero : ∫ z : E, Φ z = 0 by linarith [integral_sub h1_int h2_int]
  have hΦ_int : Integrable Φ volume := h1_int.sub h2_int
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have heq_orth : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ Φ ((p.1 : E) + p.2 • e)) =
      Φ ∘ ⇑(TauCeti.orthogonalLineEquiv e he) :=
    funext fun ⟨w, t⟩ ↦ by simp [TauCeti.orthogonalLineEquiv_apply]
  have hΦ_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ Φ ((p.1 : E) + p.2 • e))
      (volume.prod volume) := by
    rw [heq_orth]
    exact (hmp.integrable_comp_emb
      (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
        hΦ_int
  have hdisint : ∫ z : E, Φ z = ∫ w : (ℝ ∙ e)ᗮ, ∫ t : ℝ, Φ ((w : E) + t • e) := by
    have h1 := hmp.integral_comp
      (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv.measurableEmbedding Φ
    rw [← h1, ← integral_prod _ hΦ_prod, heq_orth]; rfl
  rw [hdisint]
  obtain ⟨M, hM⟩ := hρ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hΦ_prod.prod_right_ae] with w hw_int
  set R : ℝ := max M 0 + ‖x - (w : E)‖ + 1
  have hR_pos : 0 < R := by positivity
  have hout : ∀ t : ℝ, R ≤ |t| → x - ((w : E) + t • e) ∉ tsupport ρ := fun t ht hmem ↦ by
    have hle : ‖x - ((w : E) + t • e)‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
    have hge : |t| - ‖x - (w : E)‖ ≤ ‖x - ((w : E) + t • e)‖ := by
      rw [show x - ((w : E) + t • e) = (x - (w : E)) - t • e by abel]
      have htri := norm_sub_norm_le (t • e) (x - (w : E))
      rwa [norm_sub_rev (t • e), norm_smul, Real.norm_eq_abs, he, mul_one] at htri
    linarith [le_max_left M 0]
  have hΦ_out : ∀ t : ℝ, R ≤ |t| → Φ ((w : E) + t • e) = 0 := fun t ht ↦ by
    have hnot := hout t ht
    simp [Φ, image_eq_zero_of_notMem_tsupport hnot,
      Function.notMem_support.mp fun hs ↦ hnot (support_fderiv_subset ℝ hs)]
  let ψ : ℝ → ℝ := fun t ↦ ρ (x - ((w : E) + t • e)) * h ((w : E) + t • e)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-Φ ((w : E) + t • e)) t := fun t ↦ by
    have hray2 : HasDerivAt (fun s : ℝ ↦ (w : E) + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add (w : E)
    have hray1 : HasDerivAt (fun s : ℝ ↦ x - ((w : E) + s • e)) (-e) t := by
      convert (hasDerivAt_const t x).sub hray2 using 1; simp
    have hd1 : HasDerivAt (fun s : ℝ ↦ ρ (x - ((w : E) + s • e)))
        (-(fderiv ℝ ρ (x - ((w : E) + t • e)) e)) t := by
      have hc := (hρ_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hray1
      rwa [map_neg] at hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ h ((w : E) + s • e))
        ⟪gradient h ((w : E) + t • e), e⟫ t := by
      have hc := (hh _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hray2
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    convert hd1.mul hd2 using 1
    by_cases hmem : (w : E) + t • e ∈ U
    · simp only [Φ, Set.indicator_of_mem hmem]; ring
    · have hnot : x - ((w : E) + t • e) ∉ tsupport ρ := fun hs ↦ hmem (by
        have := hxU _ hs; rwa [sub_sub_cancel] at this)
      simp [Φ, image_eq_zero_of_notMem_tsupport hnot,
        Function.notMem_support.mp fun hs ↦ hnot (support_fderiv_subset ℝ hs)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun t _ ↦ hψ_deriv t) hw_int.neg.intervalIntegrable
  have hψR : ψ R = 0 := by
    have h0 := image_eq_zero_of_notMem_tsupport (hout R (by rw [abs_of_pos hR_pos]))
    simp [ψ, h0]
  have hψnegR : ψ (-R) = 0 := by
    have h0 := image_eq_zero_of_notMem_tsupport
      (hout (-R) (by rw [abs_neg, abs_of_pos hR_pos]))
    dsimp only [ψ]; rw [h0, zero_mul]
  rw [hψR, hψnegR, sub_self, intervalIntegral.integral_of_le (by linarith)] at hftc
  have hfull : ∫ t : ℝ, -Φ ((w : E) + t • e) = ∫ t in Set.Ioc (-R) R, -Φ ((w : E) + t • e) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : R ≤ |t| := by
      rcases ht with hle | hgt <;> [ (rw [le_abs]; right; linarith); (rw [le_abs]; left; linarith) ]
    simp [hΦ_out t habs]
  rw [hftc, integral_neg] at hfull
  exact neg_eq_zero.mp hfull

/-- Weighted $L^2$-norm convergence: if `Fn → F` in `L²(volume)` and `0 ≤ w x ≤ M` everywhere,
then `∫ w x * ‖Fn i x‖ ^ 2 ∂volume → ∫ w x * ‖F x‖ ^ 2 ∂volume`. -/
theorem tendsto_integral_mul_norm_sq_of_tendsto_eLpNorm_two
    {G : Type*} [NormedAddCommGroup G] {ι : Type*} {l : Filter ι}
    {w : E → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w volume)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_le : ∀ x, w x ≤ M)
    {F : E → G} {Fn : ι → E → G}
    (hF : MemLp F 2 volume) (hFn : ∀ i, MemLp (Fn i) 2 volume)
    (hlim : Tendsto (fun i ↦ eLpNorm (Fn i - F) 2 volume) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, w x * ‖Fn i x‖ ^ 2) l (𝓝 (∫ x, w x * ‖F x‖ ^ 2)) := by
  have hint_sq : ∀ {H : E → G}, MemLp H 2 volume →
      Integrable (fun x ↦ ‖H x‖ ^ 2) volume := fun hH ↦
    (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mp hH
  have hint_w : ∀ {H : E → G}, MemLp H 2 volume →
      Integrable (fun x ↦ w x * ‖H x‖ ^ 2) volume := fun hH ↦
    ((hint_sq hH).const_mul M).mono' (hw_m.mul (hH.aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hw_le x) (sq_nonneg _))
  have hdiff_lim : Tendsto (fun i ↦ ∫ x, ‖Fn i x - F x‖ ^ 2) l (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ (eLpNorm (Fn i - F) 2 volume).toReal ^ 2) l (𝓝 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).pow 2
    refine hsq.congr fun i ↦ ?_
    have hmem : MemLp (Fn i - F) 2 volume := (hFn i).sub hF
    have hexp : ((2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      hexp, Real.rpow_one]
    have hint_d : Integrable (fun x ↦ ‖Fn i x - F x‖ ^ 2) volume := hint_sq hmem
    have hlint : ∫⁻ x, ‖(Fn i - F) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖Fn i x - F x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Pi.sub_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num), Real.rpow_two]
    rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I := ∫ x, w x * ‖F x‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw_nn x) (sq_nonneg _)
  set η : ℝ := ε / (2 * (I + 1))
  have hη : 0 < η := by positivity
  have hM_nn : 0 ≤ M := (hw_nn 0).trans (hw_le 0)
  set Cη : ℝ := (1 + η⁻¹) * (M + 1)
  have hCη : 0 < Cη := by positivity
  filter_upwards [hdiff_lim.eventually (Metric.ball_mem_nhds 0 (div_pos (half_pos hε) hCη))]
    with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hi
  rw [Real.dist_eq]
  have hpw : ∀ x : E, |w x * ‖Fn i x‖ ^ 2 - w x * ‖F x‖ ^ 2| ≤
      M * (1 + η⁻¹) * ‖Fn i x - F x‖ ^ 2 + η * (w x * ‖F x‖ ^ 2) := fun x ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nn x)]
    set a := ‖Fn i x‖; set b := ‖F x‖; set d := ‖Fn i x - F x‖
    have hab : |a - b| ≤ d := abs_norm_sub_norm_le (Fn i x) (F x)
    have hsq_diff : |a ^ 2 - b ^ 2| ≤ (1 + η⁻¹) * d ^ 2 + η * b ^ 2 := by
      have hfac : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
          mul_comm]
      have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
      have h1 : |a - b| * (a + b) ≤ d * (d + 2 * b) :=
        mul_le_mul hab (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have hyoung : 2 * d * b ≤ η⁻¹ * d ^ 2 + η * b ^ 2 := by
        have hnn : 0 ≤ (Real.sqrt η⁻¹ * d - Real.sqrt η * b) ^ 2 := sq_nonneg _
        have hsq1 : Real.sqrt η⁻¹ ^ 2 = η⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hη.le)
        have hsq2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
        have hprod : Real.sqrt η⁻¹ * Real.sqrt η = 1 := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr hη.le), inv_mul_cancel₀ hη.ne', Real.sqrt_one]
        have hexp : (Real.sqrt η⁻¹ * d - Real.sqrt η * b) ^ 2 =
            η⁻¹ * d ^ 2 - 2 * d * b + η * b ^ 2 := by
          linear_combination d ^ 2 * hsq1 - 2 * d * b * hprod + b ^ 2 * hsq2
        linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq_diff (hw_nn x)
    have hwM : w x * ((1 + η⁻¹) * d ^ 2) ≤ M * (1 + η⁻¹) * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right (hw_le x)
        (mul_nonneg (by positivity : 0 ≤ 1 + η⁻¹) (sq_nonneg d))
      linarith
    linarith
  have hdiff_int : Integrable (fun x : E ↦ ‖Fn i x - F x‖ ^ 2) volume := hint_sq ((hFn i).sub hF)
  have hbound : |(∫ x, w x * ‖Fn i x‖ ^ 2) - I| ≤
      M * (1 + η⁻¹) * (∫ x, ‖Fn i x - F x‖ ^ 2) + η * I := by
    rw [← integral_sub (hint_w (hFn i)) (hint_w hF)]
    calc |∫ x, (w x * ‖Fn i x‖ ^ 2 - w x * ‖F x‖ ^ 2)|
        = ‖∫ x, (w x * ‖Fn i x‖ ^ 2 - w x * ‖F x‖ ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖w x * ‖Fn i x‖ ^ 2 - w x * ‖F x‖ ^ 2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (M * (1 + η⁻¹) * ‖Fn i x - F x‖ ^ 2 + η * (w x * ‖F x‖ ^ 2)) :=
          integral_mono ((hint_w (hFn i)).sub (hint_w hF)).norm
            ((hdiff_int.const_mul _).add ((hint_w hF).const_mul η))
            fun x ↦ by rw [Real.norm_eq_abs]; exact hpw x
      _ = M * (1 + η⁻¹) * (∫ x, ‖Fn i x - F x‖ ^ 2) + η * I := by
          rw [integral_add (hdiff_int.const_mul _) ((hint_w hF).const_mul η),
            integral_const_mul, integral_const_mul]
  have hterm1 : M * (1 + η⁻¹) * (∫ x, ‖Fn i x - F x‖ ^ 2) < ε / 2 := by
    have h1 : M * (1 + η⁻¹) ≤ Cη := by dsimp only [Cη]; nlinarith [hη]
    have h2 := mul_lt_mul_of_pos_left hi hCη
    rw [mul_div_cancel₀ _ hCη.ne'] at h2
    nlinarith [integral_nonneg (μ := volume) (f := fun x ↦ ‖Fn i x - F x‖ ^ 2)
      (fun _ ↦ sq_nonneg _)]
  have hterm2 : η * I < ε / 2 := by
    have h1 : η * I < η * (I + 1) := mul_lt_mul_of_pos_left (lt_add_one I) hη
    have h2 : η * (I + 1) = ε / 2 := by dsimp only [η]; field_simp [show I + 1 ≠ 0 by linarith]
    linarith
  linarith

/-- Smooth radial cutoff extension: for any probability measure `μ` on `E`, a Poincaré inequality
for compactly supported everywhere-differentiable functions extends to all everywhere-differentiable
functions `f` with `f, ‖gradient f ·‖ ∈ L²(μ)`. -/
theorem variance_le_integral_norm_gradient_sq_of_hasCompactSupport
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hcomp : ∀ h : E → ℝ, Differentiable ℝ h → HasCompactSupport h →
      MemLp h 2 μ → MemLp (fun x ↦ ‖gradient h x‖) 2 μ →
      variance h μ ≤ C * ∫ x, ‖gradient h x‖ ^ 2 ∂μ)
    {f : E → ℝ} (hf : Differentiable ℝ f) (hf2 : MemLp f 2 μ)
    (hg2 : MemLp (fun x ↦ ‖gradient f x‖) 2 μ) :
    variance f μ ≤ C * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  obtain ⟨c, hc0, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  have hex : ∀ n : ℕ, ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
      EqOn ψ 1 (Metric.closedBall (0 : E) (n + 1 : ℝ)) ∧
      tsupport ψ ⊆ Metric.closedBall (0 : E) (2 * (n + 1 : ℝ)) ∧
      (∀ x, ‖gradient ψ x‖ ≤ c / (n + 1 : ℝ)) := fun n ↦ by
    obtain ⟨ψ, h1, h2, h3, h4, h5, _⟩ :=
      hcut (0 : E) (r := (n + 1 : ℝ)) (R := 2 * (n + 1 : ℝ)) (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨ψ, h1, h2, h3, h4, fun x ↦ ?_⟩
    simpa [show 2 * ((n : ℝ) + 1) - ((n : ℝ) + 1) = (n : ℝ) + 1 by ring] using h5 x
  choose ψ hψ_cd hψ_rng hψ_one hψ_supp hψ_grad using hex
  let hn : ℕ → E → ℝ := fun n x ↦ ψ n x * f x
  have hψ_bdd : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1 := fun n x ↦ hψ_rng n (mem_range_self x)
  have hhn_diff : ∀ n, Differentiable ℝ (hn n) := fun n ↦
    ((hψ_cd n).differentiable (by simp)).mul hf
  have hhn_supp : ∀ n, HasCompactSupport (hn n) := fun n ↦
    (show HasCompactSupport (ψ n) from
      (isCompact_closedBall (0 : E) (2 * (n + 1 : ℝ))).of_isClosed_subset
        (isClosed_tsupport _) (hψ_supp n)).mul_right
  have hhn_le : ∀ n x, |hn n x| ≤ |f x| := fun n x ↦ by
    dsimp only [hn]; rw [abs_mul, abs_of_nonneg (hψ_bdd n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n x).2
  have hhn_grad : ∀ n x,
      gradient (hn n) x = ψ n x • gradient f x + f x • gradient (ψ n) x := fun n x ↦ by
    apply ext_inner_right ℝ; intro v
    have hm : HasFDerivAt (hn n) (ψ n x • fderiv ℝ f x + f x • fderiv ℝ (ψ n) x) x := by
      convert (((hψ_cd n).differentiable (by simp) x).hasFDerivAt).mul (hf x).hasFDerivAt using 1
    rw [inner_gradient_left, hm.fderiv, add_apply, smul_apply, smul_apply, inner_add_left,
      inner_smul_left, inner_smul_left, inner_gradient_left, inner_gradient_left]
    simp
  have hhn_grad_le : ∀ n x, ‖gradient (hn n) x‖ ≤ ‖gradient f x‖ + c * |f x| := fun n x ↦ by
    rw [hhn_grad n x]
    calc ‖ψ n x • gradient f x + f x • gradient (ψ n) x‖
        ≤ ‖ψ n x • gradient f x‖ + ‖f x • gradient (ψ n) x‖ := norm_add_le _ _
      _ = ψ n x * ‖gradient f x‖ + |f x| * ‖gradient (ψ n) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hψ_bdd n x).1, Real.norm_eq_abs]
      _ ≤ 1 * ‖gradient f x‖ + |f x| * (c / (n + 1 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (hψ_bdd n x).2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hψ_grad n x) (abs_nonneg _))
      _ ≤ ‖gradient f x‖ + c * |f x| := by
          have hdiv : c / ((n : ℝ) + 1) ≤ c :=
            div_le_self hc0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [abs_nonneg (f x)]
  have hsum_mem2 : MemLp (fun x : E ↦ ‖gradient f x‖ + c * |f x|) 2 μ :=
    (hg2.add (hf2.norm.const_mul c)).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  have hhn_mem2 : ∀ n, MemLp (hn n) 2 μ := fun n ↦
    hf2.norm.mono' (hhn_diff n).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hhn_le n x)
  have hhn_gmem2 : ∀ n, MemLp (fun x ↦ ‖gradient (hn n) x‖) 2 μ := fun n ↦
    hsum_mem2.mono' (TauCeti.measurable_gradient (hn n)).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hhn_grad_le n x)
  have hψ_lim : ∀ x : E, Tendsto (fun n ↦ ψ n x) atTop (𝓝 1) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn_ge
    symm; refine hψ_one n ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn_ge]
  have hvar_lim : Tendsto (fun n ↦ variance (hn n) μ) atTop (𝓝 (variance f μ)) := by
    have h1 := tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ (hhn_diff n).continuous.aestronglyMeasurable) (hf2.integrable one_le_two).norm
      (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hhn_le n x)
      (ae_of_all _ fun x ↦ by simpa [hn] using (hψ_lim x).mul_const (f x))
    have h2 : Tendsto (fun n ↦ ∫ x, (hn n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (f x) ^ 2 ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ (f x) ^ 2)
        (fun n ↦ ((hhn_diff n).continuous.pow 2).aestronglyMeasurable) hf2.integrable_sq
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (hn n x), ← sq_abs (f x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hhn_le n x) 2)
        (ae_of_all _ fun x ↦ by
          simpa [hn, mul_pow] using ((hψ_lim x).pow 2).mul_const ((f x) ^ 2))
    have heq : (fun n ↦ variance (hn n) μ) =
        fun n ↦ (∫ x, (hn n x) ^ 2 ∂μ) - (∫ x, hn n x ∂μ) ^ 2 :=
      funext fun n ↦ variance_eq_sub (hhn_mem2 n)
    rw [heq, variance_eq_sub hf2]; exact h2.sub (h1.pow 2)
  have hgrad_lim : Tendsto (fun n ↦ ∫ x, ‖gradient (hn n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((TauCeti.measurable_gradient (hn n)).norm.pow_const 2).aestronglyMeasurable)
      hsum_mem2.integrable_sq (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hhn_grad_le n x) 2)
      (ae_of_all _ fun x ↦ ?_)
    have hgx : Tendsto (fun n ↦ gradient (hn n) x) atTop (𝓝 (gradient f x)) := by
      have hterm1 : Tendsto (fun n ↦ ψ n x • gradient f x) atTop (𝓝 (gradient f x)) := by
        simpa using (hψ_lim x).smul_const (gradient f x)
      have hterm2 : Tendsto (fun n ↦ f x • gradient (ψ n) x) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : ∀ n : ℕ, ‖f x • gradient (ψ n) x‖ ≤ |f x| * (c / ((n : ℝ) + 1)) := fun n ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hψ_grad n x) (abs_nonneg _)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
        have hinv : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.const_mul |f x|
      simpa [hhn_grad] using hterm1.add hterm2
    exact (hgx.norm).pow 2
  exact le_of_tendsto_of_tendsto hvar_lim (hgrad_lim.const_mul C)
    (Eventually.of_forall fun n ↦ hcomp (hn n) (hhn_diff n) (hhn_supp n)
      (hhn_mem2 n) (hhn_gmem2 n))

end Approximation

/-! ### 4. Strongly Log-Concave and Gaussian-Weighted Brascamp–Lieb Inequalities -/

section StronglyLogConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brascamp–Lieb Poincaré inequality for strongly log-concave measures**: if `V : E → ℝ` is
`κ`-strongly convex (`0 < κ`) and `f : E → ℝ` is everywhere differentiable with
`f, ‖gradient f ·‖ ∈ L²(logConcaveMeasure V)`, then
`variance f (logConcaveMeasure V) ≤ κ⁻¹ * ∫ x, ‖gradient f x‖ ^ 2 ∂(logConcaveMeasure V)`. -/
theorem StrongConvexOn.variance_le_inv_mul_integral_norm_gradient_sq
    {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V)
    {f : E → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (logConcaveMeasure V))
    (hg2 : MemLp (fun x ↦ ‖gradient f x‖) 2 (logConcaveMeasure V)) :
    variance f (logConcaveMeasure V) ≤
      κ⁻¹ * ∫ x, ‖gradient f x‖ ^ 2 ∂(logConcaveMeasure V) := by
  have : IsProbabilityMeasure (logConcaveMeasure V) := hV.isProbabilityMeasure_logConcaveMeasure hκ
  refine variance_le_integral_norm_gradient_sq_of_hasCompactSupport
    (fun h hh hsupp hh2 hhg2 ↦ ?_) hf hf2 hg2
  have hgrad_int_vol : Integrable (fun x : E ↦ ‖gradient h x‖ ^ 2) volume := by
    by_cases hne : (tsupport h).Nonempty
    · obtain ⟨x₀, _, hx₀_min⟩ := hsupp.isCompact.exists_isMinOn hne
        hV.continuous_logConcaveDensity.continuousOn
      set c₀ := logConcaveDensity V x₀
      have hc₀ : 0 < c₀ := hV.logConcaveDensity_pos hκ x₀
      have hsq_mu : Integrable (fun x : E ↦ logConcaveDensity V x * ‖gradient h x‖ ^ 2) volume := by
        have h1 := hhg2.integrable_sq
        rw [logConcaveMeasure_def, integrable_withDensity_iff
          hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
        refine h1.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ x).le, mul_comm]
      refine (hsq_mu.const_mul c₀⁻¹).mono'
        ((TauCeti.measurable_gradient h).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ tsupport h
      · have h1 := mul_le_mul_of_nonneg_right (hx₀_min hx) (sq_nonneg ‖gradient h x‖)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₀.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at h2
      · rw [TauCeti.gradient_of_notMem_tsupport hx, norm_zero, zero_pow two_ne_zero]
        have := hV.logConcaveDensity_pos hκ x; positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : (fun x : E ↦ ‖gradient h x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; simp [TauCeti.gradient_of_notMem_tsupport (by simp [hne] : x ∉ tsupport h)]
      rw [h0]; exact integrable_zero E ℝ volume
  have hgrad_memLp2 : MemLp (gradient h) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (TauCeti.measurable_gradient h).aestronglyMeasurable).mpr
      hgrad_int_vol
  have hgrad_int1 : Integrable (gradient h) volume := by
    have : Fact (volume (tsupport h) < (∞ : ℝ≥0∞)) := ⟨hsupp.isCompact.measure_lt_top⟩
    have h1 : IntegrableOn (gradient h) (tsupport h) volume :=
      (hgrad_memLp2.restrict (tsupport h)).integrable one_le_two
    rw [← integrable_indicator_iff (isClosed_tsupport h).measurableSet] at h1
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport h
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, TauCeti.gradient_of_notMem_tsupport hx]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let gn : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] h
  have hgn_c2 : ∀ n, ContDiff ℝ 2 (gn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((ρ n).contDiff_normed (n := 2)) hh.continuous.locallyIntegrable
  have hgn_supp : ∀ n, HasCompactSupport (gn n) := fun n ↦
    ((isCompact_closedBall (0 : E) (ρ n).rOut).add hsupp.isCompact).of_isClosed_subset
      (isClosed_tsupport _) ((ρ n).tsupport_normed_convolution_subset)
  have hgn_grad : ∀ n, gradient (gn n) = (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] gradient h :=
    fun n ↦ funext fun x ↦ by
      have h1 := gradient_convolution_eq_of_differentiable hh isOpen_univ
        (by simpa [IntegrableOn] using hgrad_int1) ((ρ n).contDiff_normed (n := 1))
        ((ρ n).hasCompactSupport_normed (μ := volume)) (x := x) (fun _ _ ↦ mem_univ _)
      rwa [Set.indicator_univ] at h1
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hh.continuous
  set Mh := max M₀ 0
  have hvar_lim := tendsto_variance_of_bound (μ := logConcaveMeasure V) (M := Mh)
    (fun n ↦ (hgn_c2 n).continuous.aestronglyMeasurable) hh2
    (fun n x ↦ (ρ n).norm_normed_convolution_le (fun y ↦ (hM₀ y).trans (le_max_left _ _)) x)
    (fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hh.continuous x)
  have hgrad_lim : Tendsto (fun n ↦ ∫ x, ‖gradient (gn n) x‖ ^ 2 ∂(logConcaveMeasure V)) atTop
      (𝓝 (∫ x, ‖gradient h x‖ ^ 2 ∂(logConcaveMeasure V))) := by
    obtain ⟨C, α, hC, hα, henv⟩ := hV.exists_gaussian_envelope_logConcaveDensity hκ
    have hdens_le : ∀ x, logConcaveDensity V x ≤ C := fun x ↦
      (henv x).trans (mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])))
    have hconv_lp : Tendsto (fun n ↦ eLpNorm (gradient (gn n) - gradient h) 2 volume)
        atTop (𝓝 0) := by
      simp_rw [hgn_grad]
      exact TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hgrad_memLp2
    have hgn_lp2 : ∀ n, MemLp (gradient (gn n)) 2 volume := fun n ↦ by
      rw [hgn_grad n]
      exact (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (ρ n) hgrad_memLp2).trans_lt
        hgrad_memLp2
    have hwt := tendsto_integral_mul_norm_sq_of_tendsto_eLpNorm_two
      hV.continuous_logConcaveDensity.aestronglyMeasurable
      (fun x ↦ (hV.logConcaveDensity_pos hκ x).le) hdens_le hgrad_memLp2 hgn_lp2 hconv_lp
    have hrewrite : ∀ g : E → ℝ, ∫ x, ‖gradient g x‖ ^ 2 ∂(logConcaveMeasure V) =
        ∫ x, logConcaveDensity V x * ‖gradient g x‖ ^ 2 := fun g ↦ by
      rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
        hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1 with x
      rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ x).le, smul_eq_mul]
    simp_rw [hrewrite]; exact hwt
  exact le_of_tendsto_of_tendsto hvar_lim (hgrad_lim.const_mul κ⁻¹)
    (Eventually.of_forall fun n ↦
      variance_le_inv_mul_integral_norm_gradient_sq_of_c2c hκ hV (hgn_c2 n) (hgn_supp n))

/-- The standard Gaussian measure on `E` coincides with the strongly log-concave measure
`logConcaveMeasure (fun x ↦ (1 / 2) * ‖x‖ ^ 2)`. -/
theorem stdGaussian_eq_logConcaveMeasure_half_norm_sq :
    ProbabilityTheory.stdGaussian E = logConcaveMeasure (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  set W : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hW : StrongConvexOn Set.univ 1 W := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have : (fun x : E ↦ W x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; simp [W]
    rw [this]; exact convexOn_const 0 convex_univ
  set cE : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hcE_pos : 0 < cE := Real.rpow_pos_of_pos (by positivity) _
  have h1 : (ProbabilityTheory.stdGaussian E) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have heq_fn : (fun x : E ↦ cE * Real.exp (-‖x‖ ^ 2 / 2)) = fun x ↦ cE * Real.exp (-W x) := by
    ext x; dsimp only [W]; congr 2; ring
  have hint : Integrable (fun x : E ↦ cE * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
    rw [heq_fn]; exact (hW.integrable_exp_neg one_pos).const_mul cE
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    heq_fn, integral_const_mul, ← logConcavePartition_def] at h1
  have hcE_eq : cE = (logConcavePartition W)⁻¹ :=
    eq_inv_of_mul_eq_one_left (ENNReal.ofReal_eq_one.mp h1)
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, logConcaveMeasure_def]
  congr 1 with x
  change ENNReal.ofReal (cE * Real.exp (-‖x‖ ^ 2 / 2)) = ENNReal.ofReal (logConcaveDensity W x)
  rw [logConcaveDensity_apply, hcE_eq]
  congr 2; dsimp only [W]; ring

/-- **Gaussian-weighted convex-potential Brascamp–Lieb inequality**: if `V : E → ℝ` is convex on
`Set.univ` and `μ = (stdGaussian E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))` is a
probability measure, then every everywhere differentiable `f : E → ℝ` with
`f, ‖gradient f ·‖ ∈ L²(μ)` satisfies `variance f μ ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂μ`. -/
theorem variance_le_integral_norm_gradient_sq_withDensity_stdGaussian
    {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V)
    (hprob : IsProbabilityMeasure
      ((ProbabilityTheory.stdGaussian E).withDensity
        fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    {f : E → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 ((ProbabilityTheory.stdGaussian E).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (hg2 : MemLp (fun x ↦ ‖gradient f x‖) 2
      ((ProbabilityTheory.stdGaussian E).withDensity
        fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    variance f ((ProbabilityTheory.stdGaussian E).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (-V x))) ≤
    ∫ x, ‖gradient f x‖ ^ 2 ∂((ProbabilityTheory.stdGaussian E).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
  set W : E → ℝ := fun x ↦ V x + (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hW : StrongConvexOn Set.univ 1 W := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]; simpa [W] using hV
  set cE : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hcE_pos : 0 < cE := Real.rpow_pos_of_pos (by positivity) _
  set μ := (ProbabilityTheory.stdGaussian E).withDensity
    fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  have hμ_vol : μ = volume.withDensity fun x ↦ ENNReal.ofReal (cE * Real.exp (-W x)) := by
    simp only [μ, TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    have hm1 : Measurable (fun x : E ↦ ENNReal.ofReal (cE * Real.exp (-‖x‖ ^ 2 / 2))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const 2))).measurable.ennreal_ofReal
    have hm2 : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-V x))) :=
      (Real.continuous_exp.comp
        (continuousOn_univ.mp (hV.continuousOn isOpen_univ)).neg).measurable.ennreal_ofReal
    rw [← withDensity_mul _ hm1 hm2]
    congr 1 with x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [W]; ring
  have hcE_eq : cE = (logConcavePartition W)⁻¹ := by
    have h1 : μ Set.univ = 1 := hprob.measure_univ
    rw [hμ_vol, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hint : Integrable (fun x : E ↦ cE * Real.exp (-W x)) volume :=
      (hW.integrable_exp_neg one_pos).const_mul cE
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, ← logConcavePartition_def] at h1
    exact eq_inv_of_mul_eq_one_left (ENNReal.ofReal_eq_one.mp h1)
  have hμ_eq : μ = logConcaveMeasure W := by
    rw [hμ_vol, logConcaveMeasure_def]
    congr 1 with x; rw [logConcaveDensity_apply, hcE_eq]
  have hbl := hW.variance_le_inv_mul_integral_norm_gradient_sq one_pos hf
    (by rwa [← hμ_eq]) (by rwa [← hμ_eq])
  simpa only [← hμ_eq, inv_one, one_mul] using hbl

end StronglyLogConcave

/-! ### 5. Concrete Equality Witness -/

section Witness

/-- **Equality witness**: the standard one-dimensional Gaussian `stdGaussian ℝ` saturates the
Brascamp–Lieb Poincaré inequality on `f = id`, with both variance and expected squared gradient
norm equal to `1`. -/
theorem variance_id_eq_integral_norm_gradient_sq_stdGaussian_real :
    variance (id : ℝ → ℝ) (ProbabilityTheory.stdGaussian ℝ) = 1 ∧
      ∫ x : ℝ, ‖gradient (id : ℝ → ℝ) x‖ ^ 2 ∂(ProbabilityTheory.stdGaussian ℝ) = 1 := by
  have hvar : variance (id : ℝ → ℝ) (ProbabilityTheory.stdGaussian ℝ) = 1 := by
    simpa using ProbabilityTheory.variance_dual_stdGaussian (E := ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hgrad : ∀ x : ℝ, ‖gradient (id : ℝ → ℝ) x‖ ^ 2 = 1 := fun x ↦ by
    rw [gradient_eq_deriv', deriv_id]; simp
  refine ⟨hvar, ?_⟩
  simp_rw [hgrad]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end Witness

end MeasureTheory
